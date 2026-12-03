#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <lean/lean.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

/* Native runtime for the leanboost session worker (Session.lean): fork a warm Lean process, and keep the
   parent's heap shared with its children (persistent marking, heap sealing). */

/* fork(), waitpid() and _exit(), so a child can run one request and leave the parent untouched. */
LEAN_EXPORT lean_obj_res leanboost_fork(lean_obj_arg w) {
    (void)w;
    fflush(NULL);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fork()));
}

LEAN_EXPORT lean_obj_res leanboost_waitpid(uint32_t pid, lean_obj_arg w) {
    (void)w;
    int status = 0;
    waitpid((pid_t)pid, &status, 0);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)status));
}

/* Whether a line is already waiting on stdin, so a session parent can skip optional work before answering it. */
LEAN_EXPORT lean_obj_res leanboost_stdin_ready(lean_obj_arg w) {
    (void)w;
    struct pollfd p = {.fd = 0, .events = POLLIN};
    return lean_io_result_mk_ok(lean_box(poll(&p, 1, 0) > 0));
}

LEAN_EXPORT lean_obj_res leanboost_exit(uint32_t code, lean_obj_arg w) {
    (void)w;
    fflush(NULL);
    _exit((int)code);
}

/* For a child forked after the parent has run tasks. fork() keeps only the calling thread, but the task manager
   still counts the parent's worker threads as idle, so it would queue the child's tasks for them forever. A new
   manager starts its own workers on demand; the old one is leaked. */
LEAN_EXPORT lean_obj_res leanboost_reset_task_manager(lean_obj_arg w) {
    (void)w;
    lean_init_task_manager();
    return lean_io_result_mk_ok(lean_box(0));
}

/* Heap sealing, for a fork or snapshot taken after a warm-up. The warm-up leaves the heap full of free slots, and
   mimalloc fills those first, so every later proof writes to old pages. After leanboost_seal_heap, the calling thread and
   every thread created later allocate from a new mimalloc heap, which owns no pages yet: their objects go to memory
   that no earlier proof touched. Frees of old objects still work; mi_free finds the page from the pointer.
   Threads that already exist keep the old heap. */
static mi_heap_t *leanboost_post_heap = NULL;

/* Exported by the Lean runtime, not declared in lean.h. */
void lean_initialize_thread(void);

struct leanboost_thread_start {
    void *(*fn)(void *);
    void *arg;
};

static void *leanboost_thread_trampoline(void *p) {
    struct leanboost_thread_start s = *(struct leanboost_thread_start *)p;
    free(p);
    if (leanboost_post_heap != NULL) {
        mi_theap_set_default(mi_heap_theap(leanboost_post_heap));
    }
    return s.fn(s.arg);
}

/* Defined here, this pthread_create takes the place of libc's for the whole program (the Lean runtime included, also
   when it is a shared library, because the worker is linked with -rdynamic). Every new thread starts in the
   trampoline. */
int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*fn)(void *), void *arg) {
    static int (*real)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *) = NULL;
    if (real == NULL) {
        real = dlsym(RTLD_NEXT, "pthread_create");
    }
    struct leanboost_thread_start *s = malloc(sizeof *s);
    if (s == NULL) return EAGAIN;
    s->fn = fn;
    s->arg = arg;
    return real(t, a, leanboost_thread_trampoline, s);
}

/* Returns freed memory to the OS now (not after mimalloc's purge delay), then switches to the new heap. The result
   says whether a Lean object allocated afterwards really lives in the new heap. */
LEAN_EXPORT lean_obj_res leanboost_seal_heap(lean_obj_arg w) {
    (void)w;
    mi_collect(true);
    leanboost_post_heap = mi_heap_new();
    mi_theap_set_default(mi_heap_theap(leanboost_post_heap));
    /* Lean's allocation fast path reads its own per-thread copy of mimalloc's default; this refreshes it. Lean's
       thread entry does the same for new threads, after the trampoline above. */
    lean_initialize_thread();
    lean_object *o = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(o, 0, lean_box(0));
    uint8_t ok = mi_heap_contains(leanboost_post_heap, o);
    lean_dec_ref(o);
    return lean_io_result_mk_ok(lean_box(ok));
}

/* Marks persistent (reference count 0: never counted, never freed) every heap object reachable from `root`, also the
   ones behind objects that are already persistent. Lean's own lean_mark_persistent stops at a persistent object, so
   after `importModules (leakEnv := true)` it cannot reach what the environment builds lazily later: forced thunks of
   the constant lookup tree and of the discrimination trees. Those stay counted, and every lookup then writes to them.
   Call it when no other thread is running Lean code. Objects outside the mimalloc heap (the mapped .olean files,
   static data) are skipped: they are persistent and point to no heap object. Unfinished tasks are left alone.
   Returns the number of objects it marked. */
LEAN_EXPORT lean_obj_res leanboost_mark_deep(b_lean_obj_arg root, lean_obj_arg w) {
    (void)w;
    const size_t bits = 25, cap = (size_t)1 << bits, stack_cap = (size_t)1 << 28;
    const int flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE;
    /* Scratch memory comes straight from mmap, so the walk leaves nothing behind in the Lean heap. */
    uintptr_t *seen = mmap(NULL, cap * sizeof(uintptr_t), PROT_READ | PROT_WRITE, flags, -1, 0);
    lean_object **stack = mmap(NULL, stack_cap * sizeof(lean_object *), PROT_READ | PROT_WRITE, flags, -1, 0);
    if (seen == MAP_FAILED || stack == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("mark_deep: mmap failed")));
    }
    size_t top = 0, visited = 0, marked = 0;
    bool overflow = false;
    stack[top++] = (lean_object *)root;
    while (top > 0 && !overflow) {
        lean_object *o = stack[--top];
        if (o == NULL || lean_is_scalar(o) || !mi_is_in_heap_region(o)) continue;
        size_t i = (size_t)((((uintptr_t)o >> 3) * 0x9E3779B97F4A7C15ull) >> (64 - bits));
        while (seen[i] != 0 && seen[i] != (uintptr_t)o) i = (i + 1) & (cap - 1);
        if (seen[i] != 0) continue;
        seen[i] = (uintptr_t)o;
        if (++visited > cap / 2) { overflow = true; break; }

        lean_object **kids = NULL;
        size_t n = 0;
        lean_object *one[2] = {NULL, NULL};
        uint8_t tag = lean_ptr_tag(o);
        if (tag <= LeanMaxCtorTag) {
            kids = lean_ctor_obj_cptr(o);
            n = lean_ctor_num_objs(o);
        } else if (tag == LeanClosure) {
            kids = lean_closure_arg_cptr(o);
            n = lean_closure_num_fixed(o);
        } else if (tag == LeanArray) {
            kids = lean_array_cptr(o);
            n = lean_array_size(o);
        } else if (tag == LeanThunk) {
            one[0] = ((lean_thunk_object *)o)->m_value;
            one[1] = ((lean_thunk_object *)o)->m_closure;
            kids = one;
            n = 2;
        } else if (tag == LeanTask) {
            one[0] = ((lean_task_object *)o)->m_value;
            if (one[0] == NULL) continue;
            kids = one;
            n = 1;
        } else if (tag == LeanPromise) {
            one[0] = (lean_object *)((lean_promise_object *)o)->m_result;
            kids = one;
            n = 1;
        } else if (tag == LeanRef) {
            one[0] = ((lean_ref_object *)o)->m_value;
            kids = one;
            n = 1;
        }
        if (o->m_rc != 0) {
            o->m_rc = 0;
            marked++;
        }
        if (top + n > stack_cap) { overflow = true; break; }
        for (size_t k = 0; k < n; k++) stack[top++] = kids[k];
    }
    munmap(seen, cap * sizeof(uintptr_t));
    munmap(stack, stack_cap * sizeof(lean_object *));
    fprintf(stderr, "mark_deep: visited %zu heap objects, marked %zu%s\n", visited, marked,
            overflow ? " (stopped early: scratch memory full)" : "");
    return lean_io_result_mk_ok(lean_box_uint64(marked));
}

