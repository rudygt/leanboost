#define _GNU_SOURCE
#include <lean/lean.h>
#include <lean/version.h>

#if __has_include(<sys/socket.h>)
#include <arpa/inet.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#ifdef __linux__
#include <linux/vm_sockets.h>
#endif
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifdef __linux__
#include <sys/prctl.h>
#include <sys/syscall.h>
#endif
#ifdef __APPLE__
#include <mach-o/loader.h>
#include <mach-o/nlist.h>
#include <sys/event.h>
#endif
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#else
/* Minimal Linux/glibc ABI declarations so `sysroot/bin/leanc` can compile `runtime.c` on unprivileged
   hosts without `gcc` or `libc6-dev` installed (`lean.h` already provides stdint/stddef/stdbool/mimalloc). */
typedef long ssize_t;
typedef int pid_t;
typedef unsigned int socklen_t;
typedef unsigned short sa_family_t;
typedef unsigned long pthread_t;
typedef union { char __size[64]; long __align; } pthread_attr_t;
typedef union { char __size[48]; long __align; } pthread_mutex_t;
#define PTHREAD_MUTEX_INITIALIZER {{0}}
extern int pthread_mutex_lock(pthread_mutex_t *mutex);
extern int pthread_mutex_unlock(pthread_mutex_t *mutex);

extern int *__errno_location(void);
#define errno (*__errno_location())
#define EINTR 4
#define EAGAIN 11
#define EEXIST 17
#define ENOTSOCK 88

#define RTLD_NEXT ((void *)-1L)
#define RTLD_DEFAULT ((void *)0)
extern void *dlsym(void *handle, const char *symbol);
typedef struct { const char *dli_fname; void *dli_fbase; const char *dli_sname; void *dli_saddr; } Dl_info;
extern int dladdr(const void *addr, Dl_info *info);

#define CLOCK_MONOTONIC 1
struct timespec { long tv_sec; long tv_nsec; };
extern int clock_gettime(int clk_id, struct timespec *tp);
extern int nanosleep(const struct timespec *req, struct timespec *rem);

#define POLLIN 0x0001
struct pollfd { int fd; short events; short revents; };
extern int poll(struct pollfd *fds, unsigned long nfds, int timeout);

#define SIGKILL 9
#define SIGPIPE 13
#define SIG_IGN ((void (*)(int))1)
extern void (*signal(int sig, void (*handler)(int)))(int);
extern int kill(pid_t pid, int sig);

#define WNOHANG 1
extern pid_t fork(void);
extern pid_t waitpid(pid_t pid, int *wstatus, int options);
extern int setpgid(pid_t pid, pid_t pgid);
extern int prctl(int option, ...);
#define PR_SET_PDEATHSIG 1
extern void _exit(int status) __attribute__((noreturn));
extern long syscall(long number, ...);
#if defined(__x86_64__) || defined(__aarch64__)
#define SYS_pidfd_open 434
#endif

#define PROT_READ 0x1
#define PROT_READ 0x1
#define PROT_WRITE 0x2
#define MAP_PRIVATE 0x02
#define MAP_ANONYMOUS 0x20
#define MAP_NORESERVE 0x4000
#define MAP_FAILED ((void *)-1)
extern void *mmap(void *addr, size_t length, int prot, int flags, int fd, long offset);
extern int munmap(void *addr, size_t length);

#define O_RDONLY 0
#define O_WRONLY 01
#define O_CREAT 0100
#define O_TRUNC 01000
extern int open(const char *pathname, int flags, ...);
extern ssize_t read(int fd, void *buf, size_t count);
extern ssize_t write(int fd, const void *buf, size_t count);
extern int close(int fd);
extern long lseek(int fd, long offset, int whence);
#define SEEK_END 2
extern int unlink(const char *pathname);
extern int rename(const char *oldpath, const char *newpath);
extern int mkdir(const char *pathname, unsigned int mode);

#define AF_UNIX 1
#define AF_VSOCK 40
#define SOCK_STREAM 1
#define SOL_SOCKET 1
#define SO_REUSEADDR 2
#define MSG_NOSIGNAL 0x4000
#define VMADDR_CID_ANY (~0U)
struct sockaddr { sa_family_t sa_family; char sa_data[14]; };
struct sockaddr_un { sa_family_t sun_family; char sun_path[108]; };
struct sockaddr_vm {
    sa_family_t svm_family;
    unsigned short svm_reserved1;
    unsigned int svm_port;
    unsigned int svm_cid;
    unsigned char svm_zero[4];
};
extern int socket(int domain, int type, int protocol);
extern int setsockopt(int sockfd, int level, int optname, const void *optval, socklen_t optlen);
extern int bind(int sockfd, const struct sockaddr *addr, socklen_t addrlen);
extern int listen(int sockfd, int backlog);
extern int accept(int sockfd, struct sockaddr *addr, socklen_t *addrlen);
extern ssize_t send(int sockfd, const void *buf, size_t len, int flags);

static inline uint32_t htonl(uint32_t x) { return __builtin_bswap32(x); }
static inline uint32_t ntohl(uint32_t x) { return __builtin_bswap32(x); }

typedef struct _IO_FILE FILE;
extern FILE *stderr;
extern int fflush(FILE *stream);
extern int fprintf(FILE *stream, const char *fmt, ...);
extern int snprintf(char *str, size_t size, const char *fmt, ...);
extern void *malloc(size_t size);
extern void free(void *ptr);
extern void *memset(void *s, int c, size_t n);
extern void *memcpy(void *dest, const void *src, size_t n);
extern size_t strlen(const char *s);
extern int strcmp(const char *a, const char *b);
extern int memcmp(const void *a, const void *b, size_t n);
extern char *strchr(const char *s, int c);
extern char *strncpy(char * dst, const char *src, size_t sz);
#endif

#ifndef MSG_NOSIGNAL
/* macOS has no MSG_NOSIGNAL; the socket servers ignore SIGPIPE before they send (`signal(SIGPIPE, SIG_IGN)`). */
#define MSG_NOSIGNAL 0
#endif

/* Native runtime for the leanboost session worker (Session.lean): fork a warm Lean process, keep the
   parent's heap shared with its children or Firecracker clones (persistent marking, heap sealing), and
   serve length-prefixed requests over AF_VSOCK or AF_UNIX without touching Lean's heap for .olean uploads. */

/* fork(), waitpid() and _exit(), so a child can run one request and leave the parent untouched. */
#if (defined(__linux__) || defined(__APPLE__)) && (LEAN_VERSION_MAJOR > 4 || (LEAN_VERSION_MAJOR == 4 && LEAN_VERSION_MINOR >= 38))
/* What leanboost_reset_task_manager needs from Lean 4.38 and later and the runtime does not export: the variables
   `static task_manager * g_task_manager` and `event_loop global_ev`, and `void event_loop::start()`. Their addresses
   are read from the symbol table of the library that holds the runtime, once. */
#define LEANBOOST_RUNTIME_SYMBOLS 1
static void **leanboost_task_manager_var = NULL;
static void *leanboost_event_loop = NULL;
static void (*leanboost_event_loop_start)(void *) = NULL;
/* Set in a forked child until it resets the task manager. */
static bool leanboost_forked = false;

static void leanboost_take_symbol(const char *name, void *address) {
    if (strcmp(name, "_ZN4leanL14g_task_managerE") == 0) {
        leanboost_task_manager_var = address;
    } else if (strcmp(name, "_ZN4lean9global_evE") == 0) {
        leanboost_event_loop = address;
    } else if (strcmp(name, "_ZN4lean10event_loop5startEv") == 0) {
        leanboost_event_loop_start = (void (*)(void *))address;
    }
}

#ifdef __APPLE__
/* The symbols of a 64-bit Mach-O library loaded at `base`. Their names have one more `_` in front than in ELF. */
static void leanboost_read_symbols(const char *file, uint64_t size, char *base) {
    const struct mach_header_64 *header = (const void *)file;
    if (size < sizeof(*header) || header->magic != MH_MAGIC_64 || sizeof(*header) + header->sizeofcmds > size) {
        return;
    }
    const struct symtab_command *table = NULL;
    uint64_t text = 0; /* the address the library was linked for */
    uint64_t at = sizeof(*header), end = at + header->sizeofcmds;
    for (uint32_t i = 0; i < header->ncmds && at + sizeof(struct load_command) <= end; i++) {
        const struct load_command *cmd = (const void *)(file + at);
        if (cmd->cmdsize < sizeof(*cmd) || cmd->cmdsize > end - at) {
            return;
        }
        if (cmd->cmd == LC_SYMTAB && cmd->cmdsize >= sizeof(*table)) {
            table = (const void *)cmd;
        } else if (cmd->cmd == LC_SEGMENT_64 && cmd->cmdsize >= sizeof(struct segment_command_64)) {
            const struct segment_command_64 *segment = (const void *)cmd;
            if (strncmp(segment->segname, SEG_TEXT, sizeof(segment->segname)) == 0) {
                text = segment->vmaddr;
            }
        }
        at += cmd->cmdsize;
    }
    if (table == NULL || table->symoff + (uint64_t)table->nsyms * sizeof(struct nlist_64) > size ||
        (uint64_t)table->stroff + table->strsize > size) {
        return;
    }
    const struct nlist_64 *symbols = (const void *)(file + table->symoff);
    for (uint32_t k = 0; k < table->nsyms; k++) {
        if ((symbols[k].n_type & N_STAB) != 0 || (symbols[k].n_type & N_TYPE) != N_SECT ||
            symbols[k].n_un.n_strx >= table->strsize) {
            continue;
        }
        const char *name = file + table->stroff + symbols[k].n_un.n_strx;
        if (name[0] == '_') {
            leanboost_take_symbol(name + 1, base + (symbols[k].n_value - text));
        }
    }
}
#else
struct leanboost_elf_header {
    unsigned char ident[16];
    uint16_t type, machine;
    uint32_t version;
    uint64_t entry, phoff, shoff;
    uint32_t flags;
    uint16_t ehsize, phentsize, phnum, shentsize, shnum, shstrndx;
};
struct leanboost_elf_section {
    uint32_t name, type;
    uint64_t flags, addr, offset, size;
    uint32_t link, info;
    uint64_t addralign, entsize;
};
struct leanboost_elf_symbol {
    uint32_t name;
    unsigned char info, other;
    uint16_t shndx;
    uint64_t value, size;
};

/* The symbols of a 64-bit ELF library loaded at `base`. */
static void leanboost_read_symbols(const char *file, uint64_t size, char *base) {
    const struct leanboost_elf_header *elf = (const void *)file;
    if (size <= sizeof(*elf) || memcmp(elf->ident, "\177ELF\2", 5) != 0 ||
        elf->shoff + (uint64_t)elf->shnum * sizeof(struct leanboost_elf_section) > size) {
        return;
    }
    const struct leanboost_elf_section *sections = (const void *)(file + elf->shoff);
    for (unsigned i = 0; i < elf->shnum; i++) {
        const struct leanboost_elf_section *table = &sections[i];
        if (table->type != 2 /* SHT_SYMTAB */ || table->link >= elf->shnum) {
            continue;
        }
        const struct leanboost_elf_section *names = &sections[table->link];
        if (table->offset + table->size > size || names->offset + names->size > size) {
            continue;
        }
        const struct leanboost_elf_symbol *symbols = (const void *)(file + table->offset);
        for (uint64_t k = 0; k < table->size / sizeof(*symbols); k++) {
            unsigned type = symbols[k].info & 0xf;
            if ((type != 1 /* STT_OBJECT */ && type != 2 /* STT_FUNC */) || symbols[k].name >= names->size) {
                continue;
            }
            leanboost_take_symbol(file + names->offset + symbols[k].name, base + symbols[k].value);
        }
    }
}
#endif

static bool leanboost_have_runtime_symbols(void) {
    return leanboost_task_manager_var != NULL && leanboost_event_loop != NULL && leanboost_event_loop_start != NULL;
}

static bool leanboost_find_runtime_symbols(void) {
    if (leanboost_have_runtime_symbols()) {
        return true;
    }
    Dl_info lib;
    void *init = dlsym(RTLD_DEFAULT, "lean_init_task_manager");
    if (init == NULL || dladdr(init, &lib) == 0) {
        return false;
    }
    int fd = open(lib.dli_fname, O_RDONLY);
    if (fd < 0) {
        return false;
    }
    long size = lseek(fd, 0, SEEK_END);
    char *file = size > 0 ? mmap(NULL, (size_t)size, PROT_READ, MAP_PRIVATE, fd, 0) : MAP_FAILED;
    close(fd);
    if (file == MAP_FAILED) {
        return false;
    }
    leanboost_read_symbols(file, (uint64_t)size, lib.dli_fbase);
    munmap(file, (size_t)size);
    return leanboost_have_runtime_symbols();
}

static lean_obj_res leanboost_no_runtime_symbols(void) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(
        "leanboost does not support this version of Lean: its runtime has no g_task_manager, global_ev or event_loop::start symbol")));
}
#endif

/* Held while a new thread registers with mimalloc, and during fork(). mimalloc takes locks of the whole process to
   register a thread. A child forked at that moment gets a copy of the locks that no thread of its own will release, and
   the next thread it starts waits forever. In Lean 4.38 that was easy to hit: a request's child starts a libuv loop
   thread (see leanboost_reset_task_manager), which also cleans up after the parent's threads under such a lock, and
   then forks again for each tactic. */
static pthread_mutex_t leanboost_thread_start_lock = PTHREAD_MUTEX_INITIALIZER;

LEAN_EXPORT lean_obj_res leanboost_fork(lean_obj_arg w) {
    (void)w;
#ifdef LEANBOOST_RUNTIME_SYMBOLS
    if (!leanboost_find_runtime_symbols()) {
        return leanboost_no_runtime_symbols();
    }
#endif
    fflush(NULL);
    pthread_mutex_lock(&leanboost_thread_start_lock);
    pid_t pid = fork();
    pthread_mutex_unlock(&leanboost_thread_start_lock); /* in the child too, whose only thread is this one */
    if (pid < 0) {
        return lean_io_result_mk_ok(lean_box_uint32(0xffffffffu));
    }
#ifdef LEANBOOST_RUNTIME_SYMBOLS
    if (pid == 0) {
        leanboost_forked = true;
    }
#endif
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)pid));
}

#ifdef __APPLE__
/* macOS has no PR_SET_PDEATHSIG: a thread waits in kqueue for the parent's exit and kills this process. */
static void *leanboost_parent_watch(void *arg) {
    int kq = (int)(intptr_t)arg;
    struct kevent ev;
    while (kevent(kq, NULL, 0, &ev, 1, NULL) < 0 && errno == EINTR) {}
    kill(getpid(), SIGKILL);
    return NULL;
}
#endif

/* Kill this process with SIGKILL when its parent exits. */
LEAN_EXPORT lean_obj_res leanboost_set_pdeathsig(lean_obj_arg w) {
    (void)w;
#ifdef __linux__
    prctl(PR_SET_PDEATHSIG, SIGKILL);
#elif defined(__APPLE__)
    pid_t parent = getppid();
    int kq = kqueue();
    if (kq < 0) return lean_io_result_mk_ok(lean_box(0));
    struct kevent ev;
    EV_SET(&ev, parent, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
    /* Registration fails (ESRCH) when the parent has already exited. */
    if (kevent(kq, &ev, 1, NULL, 0, NULL) < 0 || getppid() != parent) {
        kill(getpid(), SIGKILL);
    }
    pthread_t t;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    pthread_create(&t, &attr, leanboost_parent_watch, (void *)(intptr_t)kq);
    pthread_attr_destroy(&attr);
#endif
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanboost_setpgid_self(lean_obj_arg w) {
    (void)w;
    setpgid(0, 0);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanboost_reap_any(lean_obj_arg w) {
    (void)w;
    int status = 0;
    while (waitpid(-1, &status, WNOHANG) > 0) {}
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanboost_waitpid(uint32_t pid, lean_obj_arg w) {
    (void)w;
    pid_t p = (pid_t)pid;
    if (p <= 0) {
        return lean_io_result_mk_ok(lean_box_uint32(1u));
    }
    int status = 0;
    while (waitpid(p, &status, 0) < 0 && errno == EINTR) {}
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)status));
}

static int64_t monotonic_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000 + (int64_t)(ts.tv_nsec / 1000000);
}

static void kill_pid_and_group(pid_t p) {
    if (p <= 0) return;
    /* If the child created its own process group (e.g. try_many), kill all sub-children too. */
    kill(-p, SIGKILL);
    kill(p, SIGKILL);
}

/* Wait up to `timeout_ms` (0 = no limit) for child `pid`; on timeout, SIGKILL and reap it, setting bit 31. */
LEAN_EXPORT lean_obj_res leanboost_waitpid_timeout(uint32_t pid, uint32_t timeout_ms, lean_obj_arg w) {
    (void)w;
    pid_t p = (pid_t)pid;
    if (p <= 0) {
        return lean_io_result_mk_ok(lean_box_uint32(1u));
    }
    int status = 0;
    if (timeout_ms == 0) {
        while (waitpid(p, &status, 0) < 0 && errno == EINTR) {}
        return lean_io_result_mk_ok(lean_box_uint32((uint32_t)status & 0x7fffffffu));
    }

    int64_t deadline = monotonic_ms() + (int64_t)timeout_ms;
    bool timed_out = false;
#ifdef SYS_pidfd_open
    int pfd = (int)syscall(SYS_pidfd_open, p, 0);
#else
    int pfd = -1;
#endif
    if (pfd >= 0) {
        while (true) {
            int64_t rem = deadline - monotonic_ms();
            if (rem <= 0) {
                timed_out = true;
                break;
            }
            struct pollfd pf = {.fd = pfd, .events = POLLIN};
            int r = poll(&pf, 1, (int)(rem > 60000 ? 60000 : rem));
            if (r > 0) break;
            if (r < 0 && errno == EINTR) continue;
            if (r == 0 && monotonic_ms() >= deadline) {
                timed_out = true;
                break;
            }
        }
        close(pfd);
        if (timed_out) {
            if (waitpid(p, &status, WNOHANG) > 0) {
                timed_out = false;
            } else {
                kill_pid_and_group(p);
                while (waitpid(p, &status, 0) < 0 && errno == EINTR) {}
            }
        } else {
            while (waitpid(p, &status, 0) < 0 && errno == EINTR) {}
        }
    } else {
        while (true) {
            pid_t got = waitpid(p, &status, WNOHANG);
            if (got > 0 || (got < 0 && errno != EINTR)) break;
            if (monotonic_ms() >= deadline) {
                timed_out = true;
                kill_pid_and_group(p);
                while (waitpid(p, &status, 0) < 0 && errno == EINTR) {}
                break;
            }
            struct timespec req = {.tv_sec = 0, .tv_nsec = 2000000};
            nanosleep(&req, NULL);
        }
    }
    uint32_t out = ((uint32_t)status & 0x7fffffffu) | (timed_out ? 0x80000000u : 0u);
    return lean_io_result_mk_ok(lean_box_uint32(out));
}

/* Non-blocking waitpid: 0 = still running, 1 = exited 0, 2 = non-zero exit / signal / error. */
LEAN_EXPORT lean_obj_res leanboost_try_waitpid(uint32_t pid, lean_obj_arg w) {
    (void)w;
    pid_t p = (pid_t)pid;
    if (p <= 0) {
        return lean_io_result_mk_ok(lean_box_uint32(2u));
    }
    int status = 0;
    pid_t got;
    do {
        got = waitpid(p, &status, WNOHANG);
    } while (got < 0 && errno == EINTR);
    if (got == 0) {
        return lean_io_result_mk_ok(lean_box_uint32(0u));
    }
    if (got < 0) {
        return lean_io_result_mk_ok(lean_box_uint32(2u));
    }
    uint32_t ok = (status == 0) ? 1u : 2u;
    return lean_io_result_mk_ok(lean_box_uint32(ok));
}

/* Send SIGKILL to `pid` (and its process group if any) and reap it synchronously. */
LEAN_EXPORT lean_obj_res leanboost_kill_pid(uint32_t pid, lean_obj_arg w) {
    (void)w;
    pid_t p = (pid_t)pid;
    if (p > 0) {
        kill_pid_and_group(p);
        int status = 0;
        while (waitpid(p, &status, 0) < 0 && errno == EINTR) {}
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Whether data or an incoming connection is waiting on `fd` (0 for stdin). */
LEAN_EXPORT lean_obj_res leanboost_fd_ready(uint32_t fd, lean_obj_arg w) {
    (void)w;
    struct pollfd p = {.fd = (int)fd, .events = POLLIN};
    return lean_io_result_mk_ok(lean_box(poll(&p, 1, 0) > 0));
}

LEAN_EXPORT lean_obj_res leanboost_stdin_ready(lean_obj_arg w) {
    return leanboost_fd_ready(0, w);
}

LEAN_EXPORT lean_obj_res leanboost_exit(uint32_t code, lean_obj_arg w) {
    (void)w;
    fflush(NULL);
    _exit((int)code);
}

/* For a child forked after the parent has run tasks. fork() keeps only the calling thread, but the task manager
   still counts the parent's worker threads as idle, so it would queue the child's tasks for them forever. A new
   manager starts its own workers on demand; the old one is leaked.

   Since Lean 4.38, lean_init_task_manager keeps a manager that exists, so the old one is forgotten first. It also
   takes the lock of libuv's event loop, and starting a process needs that loop's thread. A child has neither: the
   parent's loop thread, which it does not have, holds the lock. So it first starts a loop of its own over the old
   one, which is leaked too. */
LEAN_EXPORT lean_obj_res leanboost_reset_task_manager(lean_obj_arg w) {
    (void)w;
#ifdef LEANBOOST_RUNTIME_SYMBOLS
    if (!leanboost_find_runtime_symbols()) {
        return leanboost_no_runtime_symbols();
    }
    *leanboost_task_manager_var = NULL;
    if (leanboost_forked) {
        leanboost_forked = false;
        leanboost_event_loop_start(leanboost_event_loop);
    }
    lean_init_task_manager();
#else
    lean_init_task_manager();
#endif
    return lean_io_result_mk_ok(lean_box(0));
}

/* Heap sealing, for a fork or snapshot taken after a warm-up. The warm-up leaves the heap full of free slots, and
   mimalloc fills those first, so every later proof writes to old pages. After leanboost_seal_heap, the calling thread and
   every thread created later allocate from a new mimalloc heap, which owns no pages yet: their objects go to memory
   that no earlier proof touched. Frees of old objects still work; mi_free finds the page from the pointer.
   Threads that already exist keep the old heap. */
#ifndef MI_MALLOC_VERSION
/* slean's runtime has an allocator of its own instead of mimalloc. Its heap is neither sealed nor marked. */
#define MI_MALLOC_VERSION 0
typedef void mi_heap_t;
static void mi_thread_init(void) {}
static void mi_collect(bool force) { (void)force; }
static mi_heap_t *mi_heap_new(void) { return NULL; }
static bool mi_is_in_heap_region(const void *p) { (void)p; return false; }
#endif

static mi_heap_t *leanboost_post_heap = NULL;

/* Sealing needs mimalloc 3 (Lean 4.34 and later), where each thread allocates through a `theap` view of a heap. With
   mimalloc 2 (Lean 4.33), switching the default heap this way crashes the worker, so the heap is not sealed there:
   leanboost_seal_heap only returns freed memory and answers false. */
#if MI_MALLOC_VERSION >= 30000
#define LEANBOOST_CAN_SEAL 1
static void leanboost_use_heap(mi_heap_t *h) { mi_theap_set_default(mi_heap_theap(h)); }
#else
#define LEANBOOST_CAN_SEAL 0
static void leanboost_use_heap(mi_heap_t *h) { (void)h; }
#endif

/* Exported by the Lean runtime, not declared in lean.h. */
void lean_initialize_thread(void);

struct leanboost_thread_start {
    void *(*fn)(void *);
    void *arg;
};

static void *leanboost_thread_trampoline(void *p) {
    struct leanboost_thread_start s = *(struct leanboost_thread_start *)p;
    free(p);
    pthread_mutex_lock(&leanboost_thread_start_lock);
    mi_thread_init();
    if (leanboost_post_heap != NULL) {
        leanboost_use_heap(leanboost_post_heap);
    }
    pthread_mutex_unlock(&leanboost_thread_start_lock);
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
#if !LEANBOOST_CAN_SEAL
    return lean_io_result_mk_ok(lean_box(0));
#endif
    leanboost_post_heap = mi_heap_new();
    leanboost_use_heap(leanboost_post_heap);
    /* Lean's allocation fast path reads its own per-thread copy of mimalloc's default; this refreshes it. Lean's
       thread entry does the same for new threads, after the trampoline above. */
    lean_initialize_thread();
    lean_object *o = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(o, 0, lean_box(0));
#if LEANBOOST_CAN_SEAL
    uint8_t ok = mi_heap_contains(leanboost_post_heap, o);
#else
    uint8_t ok = 0;
#endif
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

/* AF_VSOCK and AF_UNIX framed socket transport for Firecracker snapshot clones and local socket tests. */

LEAN_EXPORT lean_obj_res leanboost_vsock_listen(uint32_t port, lean_obj_arg w) {
    (void)w;
#ifndef __linux__
    (void)port;
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("AF_VSOCK needs Linux")));
#else
    signal(SIGPIPE, SIG_IGN);
    int fd = socket(AF_VSOCK, SOCK_STREAM, 0);
    if (fd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("socket(AF_VSOCK) failed")));
    }
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_vm sa;
    memset(&sa, 0, sizeof(sa));
    sa.svm_family = AF_VSOCK;
    sa.svm_cid = VMADDR_CID_ANY;
    sa.svm_port = port;
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("bind(AF_VSOCK) failed")));
    }
    if (listen(fd, 64) < 0) {
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("listen(AF_VSOCK) failed")));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
#endif
}

LEAN_EXPORT lean_obj_res leanboost_unix_listen(b_lean_obj_arg path_obj, lean_obj_arg w) {
    (void)w;
    signal(SIGPIPE, SIG_IGN);
    const char *path = lean_string_cstr(path_obj);
    struct sockaddr_un sa;
    memset(&sa, 0, sizeof(sa));
    sa.sun_family = AF_UNIX;
    if (strlen(path) >= sizeof(sa.sun_path)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("unix socket path too long")));
    }
    unlink(path);
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("socket(AF_UNIX) failed")));
    }
    strncpy(sa.sun_path, path, sizeof(sa.sun_path) - 1);
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("bind(AF_UNIX) failed")));
    }
    if (listen(fd, 64) < 0) {
        close(fd);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("listen(AF_UNIX) failed")));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res leanboost_sock_accept(uint32_t listen_fd, lean_obj_arg w) {
    (void)w;
    int cfd;
    do {
        cfd = accept((int)listen_fd, NULL, NULL);
    } while (cfd < 0 && errno == EINTR);
    if (cfd < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("accept() failed")));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)cfd));
}

static int read_full(int fd, uint8_t *buf, size_t n) {
    size_t got = 0;
    while (got < n) {
        ssize_t r = read(fd, buf + got, n - got);
        if (r < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (r == 0) return (got == 0) ? 0 : -2;
        got += (size_t)r;
    }
    return 1;
}

static int write_full(int fd, const uint8_t *buf, size_t n) {
    size_t off = 0;
    while (off < n) {
        ssize_t r = send(fd, buf + off, n - off, MSG_NOSIGNAL);
        if (r < 0) {
            if (errno == EINTR) continue;
            if (errno == ENOTSOCK) {
                r = write(fd, buf + off, n - off);
                if (r < 0 && errno == EINTR) continue;
            }
            if (r < 0) return -1;
        }
        if (r == 0) return -1;
        off += (size_t)r;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res leanboost_fd_read_msg(uint32_t fd, lean_obj_arg w) {
    (void)w;
    uint32_t n_be = 0;
    int hr = read_full((int)fd, (uint8_t *)&n_be, 4);
    if (hr == 0) {
        return lean_io_result_mk_ok(lean_mk_string(""));
    }
    if (hr < 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("fd_read_msg: header read failed")));
    }
    uint32_t len = ntohl(n_be);
    if (len > (64u << 20)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("fd_read_msg: frame exceeds 64 MiB")));
    }
    char *buf = (char *)malloc((size_t)len + 1);
    if (!buf) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("fd_read_msg: malloc failed")));
    }
    if (len > 0 && read_full((int)fd, (uint8_t *)buf, len) != 1) {
        free(buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("fd_read_msg: body read failed")));
    }
    buf[len] = '\0';
    lean_object *s = lean_mk_string_from_bytes(buf, len);
    free(buf);
    return lean_io_result_mk_ok(s);
}

LEAN_EXPORT lean_obj_res leanboost_fd_write_msg(uint32_t fd, b_lean_obj_arg s, lean_obj_arg w) {
    (void)w;
    const char *cstr = lean_string_cstr(s);
    size_t len = lean_string_size(s) - 1; /* excludes trailing NUL */
    uint32_t n_be = htonl((uint32_t)len);
    if (write_full((int)fd, (const uint8_t *)&n_be, 4) < 0 ||
        (len > 0 && write_full((int)fd, (const uint8_t *)cstr, len) < 0)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("fd_write_msg: write failed")));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanboost_fd_close(uint32_t fd, lean_obj_arg w) {
    (void)w;
    close((int)fd);
    return lean_io_result_mk_ok(lean_box(0));
}

static bool safe_rel_path(const char *p) {
    if (p[0] == '\0' || p[0] == '/') return false;
    const char *seg = p;
    while (*seg) {
        const char *slash = strchr(seg, '/');
        size_t len = slash ? (size_t)(slash - seg) : strlen(seg);
        if (len == 0 || (len == 2 && seg[0] == '.' && seg[1] == '.')) return false;
        if (!slash) break;
        seg = slash + 1;
    }
    return true;
}

static int mkdir_parents(char *full_path) {
    for (char *p = strchr(full_path + 1, '/'); p != NULL; p = strchr(p + 1, '/')) {
        *p = '\0';
        if (mkdir(full_path, 0755) < 0 && errno != EEXIST) {
            *p = '/';
            return -1;
        }
        *p = '/';
    }
    return 0;
}

/* Stream `count` binary files (`[u32 path_len][rel_path][u64 data_len][bytes]`) from `fd` into `dest_dir`
   without allocating file contents on Lean's mimalloc heap. */
LEAN_EXPORT lean_obj_res leanboost_recv_bundle(uint32_t fd, uint32_t count, b_lean_obj_arg dest_dir_obj, lean_obj_arg w) {
    (void)w;
    const char *dest_dir = lean_string_cstr(dest_dir_obj);
    size_t dest_len = strlen(dest_dir);
    if (dest_len == 0 || dest_len > 2048) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: invalid dest_dir")));
    }
    uint8_t chunk[65536];
    uint64_t total_written = 0;

    for (uint32_t i = 0; i < count; i++) {
        uint32_t plen_be = 0;
        if (read_full((int)fd, (uint8_t *)&plen_be, 4) != 1) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: path_len read failed")));
        }
        uint32_t plen = ntohl(plen_be);
        if (plen == 0 || plen > 1024) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: invalid path_len")));
        }
        char rel[1025];
        if (read_full((int)fd, (uint8_t *)rel, plen) != 1) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: path read failed")));
        }
        rel[plen] = '\0';
        if (!safe_rel_path(rel)) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: unsafe relative path")));
        }
        uint8_t flen_buf[8];
        if (read_full((int)fd, flen_buf, 8) != 1) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: file_len read failed")));
        }
        uint32_t hi_be = 0, lo_be = 0;
        memcpy(&hi_be, flen_buf, 4);
        memcpy(&lo_be, flen_buf + 4, 4);
        uint64_t flen = ((uint64_t)ntohl(hi_be) << 32) | (uint64_t)ntohl(lo_be);
        if (flen > (256ull << 20) || total_written + flen > (1024ull << 20)) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: file or bundle exceeds size cap")));
        }

        char full[3200];
        char tmp_full[3232];
        int n = snprintf(full, sizeof(full), "%s/%s", dest_dir, rel);
        int nt = snprintf(tmp_full, sizeof(tmp_full), "%s.tmp", full);
        if (n < 0 || (size_t)n >= sizeof(full) || nt < 0 || (size_t)nt >= sizeof(tmp_full) || mkdir_parents(full) < 0) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: mkdir failed")));
        }
        int out_fd = open(tmp_full, O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (out_fd < 0) {
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: open failed")));
        }
        uint64_t rem = flen;
        while (rem > 0) {
            size_t step = rem > sizeof(chunk) ? sizeof(chunk) : (size_t)rem;
            if (read_full((int)fd, chunk, step) != 1) {
                close(out_fd);
                unlink(tmp_full);
                return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: file data read failed")));
            }
            size_t woff = 0;
            while (woff < step) {
                ssize_t wr = write(out_fd, chunk + woff, step - woff);
                if (wr < 0) {
                    if (errno == EINTR) continue;
                    close(out_fd);
                    unlink(tmp_full);
                    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: file write failed")));
                }
                woff += (size_t)wr;
            }
            rem -= step;
        }
        close(out_fd);
        if (rename(tmp_full, full) < 0) {
            unlink(tmp_full);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("recv_bundle: rename failed")));
        }
        total_written += flen;
    }
    return lean_io_result_mk_ok(lean_box_uint64(total_written));
}
