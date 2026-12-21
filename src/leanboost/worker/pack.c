/* The `.olean` pack (prototype): every module of a project's dependencies in one file, mapped once.

   Lean maps each `.olean`, `.olean.server`, `.olean.private`, `.ir.sig` and `.ir` file by itself: 55,000 mappings for
   `import Mathlib`. fork() copies each of them and the child's exit removes each again, which is most of what a
   request costs beyond Lean's own work. The files cannot share a mapping, because the pointers in a file are absolute
   and Lean derives each file's address from a hash of the module's name. So the pack tool (`LEANBOOST_PACK_TOOL`,
   run by pack.py) copies the files into one, each at its own offset, and rewrites their pointers for one address range.

   The worker maps the pack at that range and leaves Lean's loader as it is. The loader opens a file, asks for its size,
   reads its header, and maps it at the address the header names. The `open`, `__fxstat` and `mmap` below take the place
   of libc's for the whole program (see `pthread_create` in runtime.c): a file that is in the pack, unchanged since, is
   read from the pack, and its mapping is there already. Every other file goes to the kernel as before. */

#define _GNU_SOURCE
#if defined(__linux__) && defined(__LP64__) && __has_include(<sys/mman.h>)
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

/* Away from the heap and the libraries, and from mimalloc's preferred range (2 to 30 TiB). Lean may give one of the
   project's own modules an address in the pack's range (1 in 15,000 for a pack of 8 GB); it then reads that file into
   memory instead of mapping it. */
#define PACK_BASE 0x300000000000ull
#define PACK_MAGIC "leanboost-pack1"
#define PAGE 4096ull

struct pack_header {
    char magic[16];
    uint64_t total;     /* size of the pack file */
    uint64_t table_off; /* hash table of `slots` entries (a power of two), by device and inode; ino 0: empty */
    uint64_t slots;
    uint64_t files;
    uint64_t groups;
};

/* A file as it was when it was packed. Files of one module are a group: later parts point into earlier ones. */
struct pack_entry {
    uint64_t dev, ino, size;
    int64_t mtime_ns;
    uint64_t off;
    uint32_t group;
    uint16_t part, parts;
};

static size_t pack_slot(uint64_t dev, uint64_t ino, uint64_t slots) {
    return (size_t)(((ino ^ (dev << 40)) * 0x9E3779B97F4A7C15ull) >> 20) & (slots - 1);
}

#ifndef LEANBOOST_PACK_TOOL
/* ---- In the worker ---- */

static const struct pack_header *g_pack = NULL;
static const struct pack_entry *g_table = NULL;
static uint64_t g_pack_len = 0;
static int g_pack_fd = -1;
static uint8_t *g_group_state = NULL; /* 0: not opened yet, 1: read from the pack, 2: from its own files */
static uint32_t g_pack_files = 0;
static pthread_once_t g_pack_once = PTHREAD_ONCE_INIT;
/* The pack file descriptor `open` returned last and the size of the file it stands for, until `__fxstat` asks. */
static __thread int t_fd = -1;
static __thread uint64_t t_size = 0;
/* The module whose first part this thread read from the pack last: its path without the suffix. */
static __thread char t_stem[4096];
static __thread size_t t_stem_len = 0;

static const char *const PARTS[2][3] = {{".olean", ".olean.server", ".olean.private"}, {".ir.sig", ".ir", NULL}};

static bool ends_with(const char *s, size_t n, const char *suffix) {
    size_t k = strlen(suffix);
    return n >= k && memcmp(s + n - k, suffix, k) == 0;
}

/* The kind (row of PARTS) and part of a path, by its suffix. */
static bool pack_part(const char *path, size_t n, int *kind, int *part) {
    for (int k = 0; k < 2; k++)
        for (int p = 0; p < 3 && PARTS[k][p] != NULL; p++)
            if (ends_with(path, n, PARTS[k][p])) {
                *kind = k;
                *part = p;
                return true;
            }
    return false;
}

static int raw_open(const char *path, int flags, mode_t mode) {
    return (int)syscall(SYS_openat, AT_FDCWD, path, flags, mode);
}

static void *raw_mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
    return (void *)syscall(SYS_mmap, addr, len, prot, flags, fd, off);
}

static void pack_init(void) {
    const char *path = getenv("LEANBOOST_PACK_FILE");
    if (path == NULL || *path == '\0') return;
    int fd = raw_open(path, O_RDONLY | O_CLOEXEC, 0);
    if (fd < 0) return;
    struct pack_header h;
    struct stat st;
    if (pread(fd, &h, sizeof h, 0) != (ssize_t)sizeof h || memcmp(h.magic, PACK_MAGIC, sizeof h.magic) != 0 ||
        syscall(SYS_fstat, fd, &st) != 0 || (uint64_t)st.st_size != h.total) {
        close(fd);
        return;
    }
    /* Writable and private like Lean's own mapping of a file: a page is copied only if something writes to it. */
    void *want = (void *)PACK_BASE;
    void *got = raw_mmap(want, h.total, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_FIXED_NOREPLACE | MAP_NORESERVE, fd, 0);
    void *state = raw_mmap(NULL, h.groups + 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (got != want || state == MAP_FAILED) {
        if (got != MAP_FAILED) syscall(SYS_munmap, got, h.total);
        close(fd);
        return;
    }
    g_group_state = state;
    g_pack_fd = fd;
    g_table = (const struct pack_entry *)(PACK_BASE + h.table_off);
    g_pack = (const struct pack_header *)PACK_BASE;
    g_pack_len = h.total;
}

/* The entry for `path`, if the file there is the one that was packed. */
static const struct pack_entry *pack_find(const char *path) {
    struct stat st;
    if (syscall(SYS_newfstatat, AT_FDCWD, path, &st, 0) != 0) return NULL;
    uint64_t dev = st.st_dev, ino = st.st_ino, mask = g_pack->slots - 1;
    for (size_t i = pack_slot(dev, ino, g_pack->slots); g_table[i].ino != 0; i = (i + 1) & mask) {
        const struct pack_entry *e = &g_table[i];
        if (e->ino == ino && e->dev == dev)
            return e->size == (uint64_t)st.st_size &&
                           e->mtime_ns == (int64_t)st.st_mtim.tv_sec * 1000000000 + st.st_mtim.tv_nsec
                       ? e
                       : NULL;
    }
    return NULL;
}

/* Whether all files of the group whose first part `e` is `path` are the packed ones. */
static bool pack_group_unchanged(const struct pack_entry *e, const char *path, size_t n, int kind) {
    char buf[4096];
    size_t stem = n - strlen(PARTS[kind][0]);
    for (int p = 1; p < e->parts; p++) {
        if (PARTS[kind][p] == NULL || stem + strlen(PARTS[kind][p]) >= sizeof buf) return false;
        memcpy(buf, path, stem);
        strcpy(buf + stem, PARTS[kind][p]);
        const struct pack_entry *s = pack_find(buf);
        if (s == NULL || s->group != e->group || s->part != p) return false;
    }
    return true;
}

/* A descriptor to read `path` from the pack, -1 with `errno` for an error, or -2 when it is not the pack's. */
static int pack_open(const char *path) {
    size_t n = strlen(path);
    int kind, part;
    if (!pack_part(path, n, &kind, &part)) return -2;
    pthread_once(&g_pack_once, pack_init);
    if (g_pack == NULL) return -2;
    const struct pack_entry *e = pack_find(path);
    if (part == 0) {
        if (e == NULL || e->part != 0) return -2;
        uint8_t *state = &g_group_state[e->group];
        if (*state == 0) *state = pack_group_unchanged(e, path, n, kind) ? 1 : 2;
        size_t stem = n - strlen(PARTS[kind][0]);
        t_stem_len = *state == 1 && stem < sizeof t_stem ? stem : 0;
        if (t_stem_len == 0) return -2;
        memcpy(t_stem, path, stem);
    } else {
        /* Lean reads the parts of a module in order, and the first one decided where this one comes from: its pointers
           into the first part are right for one of the two places only. */
        size_t stem = n - strlen(PARTS[kind][part]);
        if (t_stem_len == 0 || stem != t_stem_len || memcmp(t_stem, path, stem) != 0) return -2;
        if (e == NULL || e->part != part || g_group_state[e->group] != 1) {
            errno = ESTALE; /* rebuilt since the first part was read */
            return -1;
        }
    }
    char self[32];
    snprintf(self, sizeof self, "/proc/self/fd/%d", g_pack_fd); /* its own offset, also if the pack was replaced */
    int fd = raw_open(self, O_RDONLY | O_CLOEXEC, 0);
    if (fd < 0) return -1;
    if (lseek(fd, (off_t)e->off, SEEK_SET) < 0) {
        close(fd);
        return -1;
    }
    t_fd = fd;
    t_size = e->size;
    __atomic_fetch_add(&g_pack_files, 1, __ATOMIC_RELAXED);
    return fd;
}

int open(const char *path, int flags, ...) {
    mode_t mode = 0;
    if ((flags & O_CREAT) || (flags & O_TMPFILE) == O_TMPFILE) {
        va_list ap;
        va_start(ap, flags);
        mode = va_arg(ap, mode_t);
        va_end(ap);
    }
    if ((flags & (O_ACCMODE | O_CREAT | O_TRUNC)) == O_RDONLY) {
        int fd = pack_open(path);
        if (fd != -2) return fd;
    }
    int fd = raw_open(path, flags, mode);
    if (fd == t_fd) t_fd = -1;
    return fd;
}

/* What `fstat` is in the glibc Lean's toolchains link against. */
int __fxstat(int ver, int fd, struct stat *st) {
    (void)ver;
    int r = (int)syscall(SYS_fstat, fd, st);
    if (r == 0 && fd >= 0 && fd == t_fd) {
        st->st_size = (off_t)t_size;
        t_fd = -1;
    }
    return r;
}

static bool in_pack(const void *addr) {
    return g_pack_len != 0 && (uintptr_t)addr - PACK_BASE < g_pack_len;
}

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
    if (fd >= 0 && in_pack(addr)) return addr;
    return raw_mmap(addr, len, prot, flags, fd, off);
}

int munmap(void *addr, size_t len) {
    if (in_pack(addr)) return 0;
    return (int)syscall(SYS_munmap, addr, len);
}

uint32_t leanboost_pack_count(void) { return g_pack_files; }

#else
/* ---- The pack tool: `leanboost-pack OUT JOBS < LIST` ----
   LIST has one path per line, the files of a module in part order, and an empty line after each module. A module the
   tool does not understand (another format, a pointer out of the module) is left out, and Lean loads its own files. */

#include <sys/statvfs.h>
#include <sys/wait.h>

struct file {
    char *path;
    struct pack_entry e;
    uint64_t base; /* the address its own header names */
};
struct group {
    uint32_t first, n;
};

struct obj { /* lean_object */
    int32_t rc;
    uint16_t cs_sz;
    uint8_t other, tag;
};

static struct file *F;
static struct group *G;

/* Rewrite one pointer: `false` when it points at no file of the group. */
static bool fix(uint64_t *p, const struct group *g) {
    uint64_t v = *p;
    if (v & 1) return true;
    for (uint32_t i = g->first; i < g->first + g->n; i++)
        if (v - F[i].base < F[i].e.size) {
            *p = PACK_BASE + F[i].e.off + (v - F[i].base);
            return true;
        }
    return false;
}

static bool fix_all(uint64_t *p, uint64_t n, const char *end, const struct group *g) {
    if (n > (uint64_t)(end - (char *)p) / 8) return false;
    for (uint64_t i = 0; i < n; i++)
        if (!fix(&p[i], g)) return false;
    return true;
}

/* Relocate a file in `b`: the walk of Lean's own `region_reader::read` (src/runtime/compact.cpp). */
static const char *relocate(char *b, uint64_t size, uint64_t new_base, const struct group *g) {
    uint8_t version = (uint8_t)b[5], gmp = (uint8_t)b[6] & 1;
    char *p, *end;
    if (version == 2) { /* to Lean 4.36: the data is the rest of the file */
        p = b + 88;
        end = b + size;
    } else if (version == 4) { /* Lean 4.37: data size, data, closures, libraries */
        uint64_t data;
        uint32_t tail[2];
        memcpy(&data, b + 88, 8);
        if (data > size || 96 + data + 8 > size) return "size";
        p = b + 96;
        end = p + data;
        memcpy(tail, end, 8);
        if (tail[0] != 0 || tail[1] != 0) return "closures";
    } else {
        return "unknown format version";
    }
    memcpy(b + 80, &new_base, 8);
    if (!fix_all((uint64_t *)p, 1, end, g)) return "root";
    p += 8;
    while (p < end) {
        struct obj *o = (struct obj *)p;
        uint64_t *w = (uint64_t *)p, left = (uint64_t)(end - p), sz;
        bool ok = true;
        if (left < 8) return "object";
        if (o->tag > 243 && left < 16) return "object";
        switch (o->tag) {
        case 244: case 253: /* promise, ref */ sz = 16; ok = fix_all(w + 1, 1, end, g); break;
        case 246: /* array */
            if (left < 24 || w[1] > w[2] || w[2] > left / 8) return "array";
            sz = 24 + 8 * w[2];
            ok = fix_all(w + 3, w[1], end, g);
            break;
        case 248: /* scalar array */
            if (left < 24 || w[2] > left) return "scalar array";
            sz = 24 + (o->other & 0x7f) * w[2];
            break;
        case 249: /* string */
            if (left < 32 || w[2] > left) return "string";
            sz = 32 + w[2];
            break;
        case 250: /* GMP integer: header, sizes, pointer to the limbs that follow */
            if (!gmp || left < 24) return "integer";
            sz = o->cs_sz;
            { int32_t limbs = *(int32_t *)(p + 12); sz = 24 + 8 * (uint64_t)(limbs < 0 ? -(int64_t)limbs : limbs); }
            ok = fix_all(w + 2, 1, end, g);
            break;
        case 251: case 252: /* thunk, task: evaluated */
            if (left < 24 || w[2] != 0) return "thunk";
            sz = 24;
            ok = fix_all(w + 1, 1, end, g);
            break;
        default:
            if (o->tag > 243) return "object kind"; /* closure, external */
            sz = o->cs_sz;
            if (sz < 8 + 8 * (uint64_t)o->other) return "constructor";
            ok = fix_all(w + 1, o->other, end, g);
        }
        if (!ok) return "pointer out of the module";
        sz = (sz + 7) & ~7ull;
        if (sz > left) return "object size";
        p += sz;
    }
    return NULL;
}

static void die(const char *what) {
    perror(what);
    exit(1);
}

static bool read_all(int fd, char *b, uint64_t n) {
    for (uint64_t k = 0; k < n;) {
        ssize_t r = read(fd, b + k, n - k);
        if (r <= 0) return false;
        k += (uint64_t)r;
    }
    return true;
}

static void write_all(int fd, const char *b, uint64_t n, uint64_t off) {
    for (uint64_t k = 0; k < n;) {
        ssize_t r = pwrite(fd, b + k, n - k, (off_t)(off + k));
        if (r <= 0) die("write");
        k += (uint64_t)r;
    }
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int jobs = atoi(argv[2]);
    size_t nf = 0, ng = 0, cf = 1 << 16, cg = 1 << 15;
    F = malloc(cf * sizeof *F);
    G = malloc(cg * sizeof *G);
    char line[8192];
    uint32_t first = 0;
    uint64_t off = PAGE;
    while (fgets(line, sizeof line, stdin)) {
        size_t n = strcspn(line, "\n");
        line[n] = '\0';
        if (n == 0) {
            if (nf > first) {
                if (ng == cg) G = realloc(G, (cg *= 2) * sizeof *G);
                G[ng++] = (struct group){first, (uint32_t)nf - first};
                for (size_t i = first; i < nf; i++) F[i].e.parts = (uint16_t)(nf - first);
            }
            first = (uint32_t)nf;
            continue;
        }
        if (nf == cf) F = realloc(F, (cf *= 2) * sizeof *F);
        if (F == NULL) die("memory");
        struct file *f = &F[nf];
        struct stat st;
        char head[88];
        int fd = open(line, O_RDONLY);
        if (fd < 0 || fstat(fd, &st) != 0) die(line);
        if (st.st_size < 96 || !read_all(fd, head, sizeof head) || memcmp(head, "olean", 5) != 0) {
            fprintf(stderr, "%s: not an .olean file\n", line);
            return 1;
        }
        close(fd);
        f->path = strdup(line);
        memcpy(&f->base, head + 80, 8);
        f->e = (struct pack_entry){st.st_dev, st.st_ino, (uint64_t)st.st_size,
                                   (int64_t)st.st_mtim.tv_sec * 1000000000 + st.st_mtim.tv_nsec, off,
                                   (uint32_t)ng, (uint16_t)(nf - first), 0};
        off += ((uint64_t)st.st_size + PAGE - 1) & ~(PAGE - 1);
        nf++;
    }
    struct pack_header h = {PACK_MAGIC, 0, off, 1024, 0, ng};
    while (h.slots < 2 * nf) h.slots *= 2;
    uint64_t table_bytes = h.slots * sizeof(struct pack_entry);
    h.total = (off + table_bytes + PAGE - 1) & ~(PAGE - 1);

    int out = open(argv[1], O_RDWR | O_CREAT | O_TRUNC, 0644);
    struct statvfs vfs;
    if (out < 0 || fstatvfs(out, &vfs) != 0) die(argv[1]);
    if ((uint64_t)vfs.f_bavail * vfs.f_frsize < h.total + (1ull << 30)) {
        fprintf(stderr, "not enough disk space: the pack needs %.1f GB\n", h.total / 1e9);
        return 1;
    }
    if (ftruncate(out, (off_t)h.total) != 0) die("ftruncate");
    uint8_t *bad = mmap(NULL, ng + 1, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    uint64_t *next = mmap(NULL, 8, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (bad == MAP_FAILED || next == MAP_FAILED) die("mmap");
    fflush(NULL);
    for (int j = 0; j < jobs; j++) {
        pid_t pid = fork();
        if (pid < 0) die("fork");
        if (pid > 0) continue;
        char *b = NULL;
        uint64_t cap = 0, k;
        while ((k = __atomic_fetch_add(next, 1, __ATOMIC_RELAXED)) < ng)
            for (uint32_t i = G[k].first; i < G[k].first + G[k].n && !bad[k]; i++) {
                uint64_t size = F[i].e.size;
                if (size > cap) b = realloc(b, cap = size * 2);
                int fd = open(F[i].path, O_RDONLY);
                struct stat st;
                const char *why = fd < 0 || b == NULL || fstat(fd, &st) != 0 || (uint64_t)st.st_size != size ||
                                          st.st_ino != F[i].e.ino || !read_all(fd, b, size)
                                      ? "changed while it was packed"
                                      : relocate(b, size, PACK_BASE + F[i].e.off, &G[k]);
                if (fd >= 0) close(fd);
                if (why != NULL) {
                    bad[k] = 1;
                    fprintf(stderr, "left out: %s (%s)\n", F[i].path, why);
                } else {
                    write_all(out, b, size, F[i].e.off);
                }
            }
        fflush(NULL);
        _exit(0);
    }
    int status, failed = 0;
    while (wait(&status) > 0) failed |= status != 0;
    if (failed) {
        fprintf(stderr, "a pack job failed\n");
        return 1;
    }
    struct pack_entry *table = calloc(1, table_bytes);
    if (table == NULL) die("memory");
    for (size_t i = 0; i < nf; i++) {
        if (bad[F[i].e.group]) continue;
        size_t s = pack_slot(F[i].e.dev, F[i].e.ino, h.slots);
        while (table[s].ino != 0 && !(table[s].ino == F[i].e.ino && table[s].dev == F[i].e.dev)) s = (s + 1) & (h.slots - 1);
        table[s] = F[i].e;
        h.files++;
    }
    write_all(out, (char *)table, table_bytes, h.table_off);
    write_all(out, (char *)&h, sizeof h, 0);
    if (close(out) != 0) die("close");
    printf("%llu %llu\n", (unsigned long long)h.files, (unsigned long long)h.total);
    return 0;
}
#endif
#else
#include <stdint.h>
uint32_t leanboost_pack_count(void) { return 0; }
#endif
