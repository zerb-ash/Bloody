#include <windows.h>
#include <winioctl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

extern volatile LONG blood_bf_pending_jobs;
void *blood_bf_window(void);

#define QUEUE 512
#define WORKERS 16
#define LARGE_AT_ONCE 4
#define LARGE (64ull << 20)

enum { ASK = 0, REPLACE = 1, KEEP_BOTH = 2 };

static volatile LONG64 bytes_done, bytes_total;
static volatile LONG files_done, files_total, scanning, errors, stop;
static ULONGLONG started;
static char first_error[1024];
static SRWLOCK error_lock = SRWLOCK_INIT;
static LONG preset;
static volatile LONG paused, checking, limit_mb;
static SRWLOCK pace_lock = SRWLOCK_INIT;
static ULONGLONG pace_free;

static void pace(uint64_t bytes) {
    while (paused && !stop) Sleep(50);
    LONG mb = limit_mb;
    if (!mb) return;
    AcquireSRWLockExclusive(&pace_lock);
    ULONGLONG now = GetTickCount64();
    if (pace_free < now) pace_free = now;
    pace_free += bytes * 1000 / ((uint64_t)mb << 20);
    ULONGLONG until = pace_free;
    ReleaseSRWLockExclusive(&pace_lock);
    while (!stop && GetTickCount64() < until) Sleep(10);
}

// Reads both files and compares them. The copy is written through to the drive first and read
// past Windows' cache, so what is compared is what was stored.
static int same_bytes(const wchar_t *a, const wchar_t *b) {
    HANDLE w = CreateFileW(b, GENERIC_WRITE, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL);
    if (w != INVALID_HANDLE_VALUE) { FlushFileBuffers(w); CloseHandle(w); }
    HANDLE x = CreateFileW(a, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    HANDLE y = CreateFileW(b, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_FLAG_NO_BUFFERING, NULL);
    if (y == INVALID_HANDLE_VALUE) y = CreateFileW(b, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL);
    const DWORD step = 1 << 20;
    char *p = VirtualAlloc(NULL, step, MEM_COMMIT, PAGE_READWRITE), *q = VirtualAlloc(NULL, step, MEM_COMMIT, PAGE_READWRITE);
    int same = x != INVALID_HANDLE_VALUE && y != INVALID_HANDLE_VALUE && p && q;
    while (same && !stop) {
        DWORD n = 0, m = 0;
        if (!ReadFile(x, p, step, &n, NULL) || !ReadFile(y, q, step, &m, NULL)) same = 0;
        else if (n != m || memcmp(p, q, n)) same = 0;
        else if (!n) break;
    }
    if (p) VirtualFree(p, 0, MEM_RELEASE);
    if (q) VirtualFree(q, 0, MEM_RELEASE);
    if (x != INVALID_HANDLE_VALUE) CloseHandle(x);
    if (y != INVALID_HANDLE_VALUE) CloseHandle(y);
    return same && !stop;
}

// `note`: the result is journalled for undo. It is not for something already there, which cannot
// be brought back, nor for anything inside a folder that is journalled as a whole.
typedef struct { wchar_t *from, *to; uint64_t size; int move, replace, note; } Task;

typedef struct Dir { wchar_t *from, *to; struct Dir *next; } Dir;

typedef struct {
    wchar_t *sources;
    wchar_t *dest;
    int move;
    Task queue[QUEUE];
    int head, count, closed;
    CRITICAL_SECTION lock;
    CONDITION_VARIABLE more, room;
    HANDLE large;
    Dir *dirs;
    BY_HANDLE_FILE_INFORMATION root;
    int has_root;
} Job;

static wchar_t *join(const wchar_t *dir, const wchar_t *name) {
    size_t a = wcslen(dir), b = wcslen(name);
    wchar_t *w = malloc((a + b + 2) * sizeof *w);
    if (!w) return NULL;
    memcpy(w, dir, a * sizeof *w);
    if (a && w[a - 1] != L'\\') w[a++] = L'\\';
    memcpy(w + a, name, (b + 1) * sizeof *w);
    return w;
}

static wchar_t *long_path(const wchar_t *in) {
    DWORD n = GetFullPathNameW(in, 0, NULL, NULL);
    if (!n) return NULL;
    wchar_t *full = malloc(((size_t)n + 1) * sizeof *full);
    wchar_t *out = malloc(((size_t)n + 9) * sizeof *out);
    if (full && out && GetFullPathNameW(in, n, full, NULL)) {
        size_t len = wcslen(full);
        while (len > 3 && full[len - 1] == L'\\') full[--len] = 0;
        if (!wcsncmp(full, L"\\\\?\\", 4)) wcscpy(out, full);
        else if (!wcsncmp(full, L"\\\\", 2)) { wcscpy(out, L"\\\\?\\UNC\\"); wcscat(out, full + 2); }
        else { wcscpy(out, L"\\\\?\\"); wcscat(out, full); }
    } else {
        free(out);
        out = NULL;
    }
    free(full);
    return out;
}

static const wchar_t *base_of(const wchar_t *path) {
    const wchar_t *s = wcsrchr(path, L'\\');
    return s ? s + 1 : path;
}

static int exists(const wchar_t *path, DWORD *attr) {
    DWORD a = GetFileAttributesW(path);
    if (attr) *attr = a;
    return a != INVALID_FILE_ATTRIBUTES;
}

static int identity(const wchar_t *path, BY_HANDLE_FILE_INFORMATION *info) {
    HANDLE h = CreateFileW(path, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING,
                           FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (h == INVALID_HANDLE_VALUE) return 0;
    int ok = GetFileInformationByHandle(h, info);
    CloseHandle(h);
    return ok;
}

static int same_object(const BY_HANDLE_FILE_INFORMATION *a, const BY_HANDLE_FILE_INFORMATION *b) {
    return a->dwVolumeSerialNumber == b->dwVolumeSerialNumber && a->nFileIndexHigh == b->nFileIndexHigh &&
           a->nFileIndexLow == b->nFileIndexLow;
}

static void fail_text(const wchar_t *path, const wchar_t *why) {
    InterlockedIncrement(&errors);
    AcquireSRWLockExclusive(&error_lock);
    if (!first_error[0]) {
        wchar_t line[400];
        _snwprintf(line, 399, L"%ls: %ls", base_of(path), why);
        line[399] = 0;
        if (!WideCharToMultiByte(CP_UTF8, 0, line, -1, first_error, sizeof first_error - 1, NULL, NULL)) first_error[0] = 0;
    }
    ReleaseSRWLockExclusive(&error_lock);
}

static void fail_code(const wchar_t *path, DWORD code) {
    wchar_t why[256] = L"";
    FormatMessageW(FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS, NULL, code, 0, why, 255, NULL);
    for (wchar_t *p = why; *p; p++) if (*p == L'\r' || *p == L'\n') *p = 0;
    fail_text(path, why[0] ? why : L"could not be copied");
}

static wchar_t *free_target(const wchar_t *dir, const wchar_t *name, int folder, int beside) {
    const wchar_t *dot = folder ? NULL : wcsrchr(name, L'.');
    if (dot == name) dot = NULL;
    int stem = dot ? (int)(dot - name) : (int)wcslen(name);
    size_t cap = wcslen(name) + 32;
    wchar_t *made = malloc(cap * sizeof *made);
    if (!made) return NULL;
    for (int n = 1; n < 10000; n++) {
        if (beside && n == 1) _snwprintf(made, cap, L"%.*ls - Copy%ls", stem, name, dot ? dot : L"");
        else if (beside) _snwprintf(made, cap, L"%.*ls - Copy (%d)%ls", stem, name, n, dot ? dot : L"");
        else _snwprintf(made, cap, L"%.*ls (%d)%ls", stem, name, n + 1, dot ? dot : L"");
        wchar_t *full = join(dir, made);
        if (!full) break;
        if (!exists(full, NULL)) { free(made); return full; }
        free(full);
    }
    free(made);
    return NULL;
}

static SRWLOCK journal_lock = SRWLOCK_INIT;
static char *journal, *journal_out;
static size_t journal_len, journal_room, journal_out_len;

static const wchar_t *plain(const wchar_t *p, wchar_t *unc) {
    if (!wcsncmp(p, L"\\\\?\\UNC\\", 8)) { *unc = 1; return p + 8; }
    *unc = 0;
    return wcsncmp(p, L"\\\\?\\", 4) ? p : p + 4;
}

static void note(wchar_t kind, const wchar_t *from, const wchar_t *to) {
    wchar_t unc_a, unc_b;
    from = plain(from, &unc_a);
    to = plain(to, &unc_b);
    size_t cap = wcslen(from) + wcslen(to) + 16;
    wchar_t *line = malloc(cap * sizeof *line);
    if (!line) return;
    _snwprintf(line, cap, L"%lc\t%ls%ls\t%ls%ls\n", kind, unc_a ? L"\\\\" : L"", from, unc_b ? L"\\\\" : L"", to);
    line[cap - 1] = 0;
    int n = WideCharToMultiByte(CP_UTF8, 0, line, -1, NULL, 0, NULL, NULL) - 1;
    AcquireSRWLockExclusive(&journal_lock);
    if (n > 0 && journal_len + (size_t)n + 1 > journal_room) {
        size_t room = (journal_len + (size_t)n + 1) * 2 + 4096;
        char *more = realloc(journal, room);
        if (more) { journal = more; journal_room = room; }
    }
    if (n > 0 && journal_len + (size_t)n + 1 <= journal_room) {
        WideCharToMultiByte(CP_UTF8, 0, line, -1, journal + journal_len, n + 1, NULL, NULL);
        journal_len += (size_t)n;
    }
    ReleaseSRWLockExclusive(&journal_lock);
    free(line);
}

void blood_bf_note(wchar_t kind, const wchar_t *from, const wchar_t *to) { note(kind, from, to); }

uint32_t blood_bf_journal_take(void) {
    AcquireSRWLockExclusive(&journal_lock);
    free(journal_out);
    journal_out = journal;
    journal_out_len = journal_len;
    journal = NULL;
    journal_len = journal_room = 0;
    ReleaseSRWLockExclusive(&journal_lock);
    return (uint32_t)journal_out_len;
}
uint32_t blood_bf_journal_byte(uint32_t i) { return i < journal_out_len ? (uint8_t)journal_out[i] : 0; }

typedef struct { uint64_t seen; } Progress;

static DWORD CALLBACK moved_bytes(LARGE_INTEGER total, LARGE_INTEGER done, LARGE_INTEGER ss, LARGE_INTEGER sd,
                                  DWORD stream, DWORD reason, HANDLE from, HANDLE to, LPVOID data) {
    (void)total; (void)ss; (void)sd; (void)stream; (void)reason; (void)from; (void)to;
    Progress *p = data;
    if ((uint64_t)done.QuadPart > p->seen) {
        uint64_t fresh = (uint64_t)done.QuadPart - p->seen;
        InterlockedAdd64(&bytes_done, (LONG64)fresh);
        p->seen = (uint64_t)done.QuadPart;
        pace(fresh);
    }
    return stop ? PROGRESS_CANCEL : PROGRESS_CONTINUE;
}

static void copy_one(Job *job, Task *t) {
    BY_HANDLE_FILE_INFORMATION a, b;
    if (t->replace && identity(t->from, &a) && identity(t->to, &b) && same_object(&a, &b)) {
        fail_text(t->from, L"source and destination are the same file");
        return;
    }
    wchar_t *write_to = t->to;
    wchar_t *part = NULL;
    if (t->replace) {
        size_t n = wcslen(t->to) + 32;
        part = malloc(n * sizeof *part);
        if (!part) { fail_code(t->from, ERROR_OUTOFMEMORY); return; }
        _snwprintf(part, n, L"%ls.%lu.bfpart", t->to, GetCurrentThreadId());
        write_to = part;
    }
    Progress p = { 0 };
    BOOL cancel = FALSE;
    // Buffered on purpose: the copy is done as soon as the data is in memory, where unbuffered
    // waits for the drive (under 100 MB/s on the one measured, once its write cache is full).
    DWORD flags = COPY_FILE_FAIL_IF_EXISTS;
    int large = t->size >= LARGE;
    if (large) WaitForSingleObject(job->large, INFINITE);
    BOOL ok = CopyFileExW(t->from, write_to, moved_bytes, &p, &cancel, flags);
    DWORD code = ok ? 0 : GetLastError();
    if (large) ReleaseSemaphore(job->large, 1, NULL);
    if (ok && checking && !same_bytes(t->from, write_to)) {
        SetFileAttributesW(write_to, FILE_ATTRIBUTE_NORMAL);
        DeleteFileW(write_to);
        if (!stop) fail_text(t->from, L"the copy did not match the original and was removed");
        free(part);
        return;
    }
    if (ok && t->replace) {
        DWORD attr;
        if (exists(t->to, &attr) && (attr & FILE_ATTRIBUTE_READONLY))
            SetFileAttributesW(t->to, attr & ~FILE_ATTRIBUTE_READONLY);
        ok = MoveFileExW(write_to, t->to, MOVEFILE_REPLACE_EXISTING);
        if (!ok) {
            code = GetLastError();
            SetFileAttributesW(write_to, FILE_ATTRIBUTE_NORMAL);
            DeleteFileW(write_to);
        }
    }
    free(part);
    if (!ok) {
        if (!stop) fail_code(t->from, code);
        return;
    }
    if (t->size > p.seen) InterlockedAdd64(&bytes_done, (LONG64)(t->size - p.seen));
    if (t->move) {
        DWORD attr;
        if (exists(t->from, &attr) && (attr & FILE_ATTRIBUTE_READONLY))
            SetFileAttributesW(t->from, attr & ~FILE_ATTRIBUTE_READONLY);
        if (!DeleteFileW(t->from)) fail_text(t->from, L"copied, but the original could not be removed");
    }
    if (t->note) note(t->move ? L'M' : L'C', t->from, t->to);
    InterlockedIncrement(&files_done);
}

static DWORD WINAPI worker(void *arg) {
    Job *job = arg;
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_BELOW_NORMAL);
    for (;;) {
        EnterCriticalSection(&job->lock);
        while (!job->count && !job->closed) SleepConditionVariableCS(&job->more, &job->lock, INFINITE);
        if (!job->count) { LeaveCriticalSection(&job->lock); return 0; }
        Task t = job->queue[job->head];
        job->head = (job->head + 1) % QUEUE;
        job->count--;
        WakeConditionVariable(&job->room);
        LeaveCriticalSection(&job->lock);
        pace(0);
        if (!stop) copy_one(job, &t);
        free(t.from);
        free(t.to);
    }
}

static void push(Job *job, const wchar_t *from, const wchar_t *to, uint64_t size, int replace, int noted) {
    Task t = { _wcsdup(from), _wcsdup(to), size, job->move, replace, noted };
    if (!t.from || !t.to) { free(t.from); free(t.to); fail_code(from, ERROR_OUTOFMEMORY); return; }
    EnterCriticalSection(&job->lock);
    while (job->count == QUEUE) SleepConditionVariableCS(&job->room, &job->lock, INFINITE);
    job->queue[(job->head + job->count) % QUEUE] = t;
    job->count++;
    WakeConditionVariable(&job->more);
    LeaveCriticalSection(&job->lock);
}

static void walk(Job *job, const wchar_t *from, const wchar_t *to, DWORD attr, uint64_t size, int replace, int depth, int covered) {
    if (stop) return;
    int folder = (attr & FILE_ATTRIBUTE_DIRECTORY) != 0;
    DWORD there;
    int taken = exists(to, &there);
    if (folder && (attr & FILE_ATTRIBUTE_REPARSE_POINT)) {
        // A junction or folder link. Moving renames the link itself; following it could copy a
        // whole drive, or delete files that live somewhere else.
        if (!(job->move && !taken && MoveFileExW(from, to, 0))) fail_text(from, L"folder links are not copied");
        else if (!covered) note(L'M', from, to);
        return;
    }
    if (taken && folder != ((there & FILE_ATTRIBUTE_DIRECTORY) != 0)) {
        fail_text(from, L"a file and a folder have the same name");
        return;
    }
    if (taken && !replace) { fail_text(from, L"already exists"); return; }

    if (job->move && !(folder && taken)) {
        BY_HANDLE_FILE_INFORMATION a, b;
        if (taken && identity(from, &a) && identity(to, &b) && same_object(&a, &b)) {
            fail_text(from, L"source and destination are the same");
            return;
        }
        if (MoveFileExW(from, to, taken ? MOVEFILE_REPLACE_EXISTING : 0)) {
            InterlockedIncrement(&files_total);
            InterlockedIncrement(&files_done);
            if (!taken && !covered) note(L'M', from, to);
            return;
        }
        DWORD code = GetLastError();
        if (code != ERROR_NOT_SAME_DEVICE && !(folder && code == ERROR_ACCESS_DENIED)) { fail_code(from, code); return; }
    }

    if (!folder) {
        InterlockedIncrement(&files_total);
        InterlockedAdd64(&bytes_total, (LONG64)size);
        push(job, from, to, size, taken, !taken && !covered);
        return;
    }

    BY_HANDLE_FILE_INFORMATION me;
    if (job->has_root && identity(from, &me) && same_object(&me, &job->root)) {
        fail_text(from, L"a folder cannot go inside itself");
        return;
    }
    if (depth > 200) { fail_text(from, L"folders are nested too deeply"); return; }
    if (!taken && !CreateDirectoryW(to, NULL)) { fail_code(from, GetLastError()); return; }
    if (!taken && !covered) {
        note(job->move ? L'M' : L'C', from, to);
        covered = 1;
    }
    if (!job->has_root) job->has_root = identity(to, &job->root);

    wchar_t *pattern = join(from, L"*");
    WIN32_FIND_DATAW d;
    HANDLE h = pattern ? FindFirstFileExW(pattern, FindExInfoBasic, &d, FindExSearchNameMatch, NULL, FIND_FIRST_EX_LARGE_FETCH)
                       : INVALID_HANDLE_VALUE;
    free(pattern);
    if (h == INVALID_HANDLE_VALUE) { fail_code(from, GetLastError()); return; }
    do {
        if (!wcscmp(d.cFileName, L".") || !wcscmp(d.cFileName, L"..")) continue;
        wchar_t *f = join(from, d.cFileName), *t = join(to, d.cFileName);
        if (f && t)
            walk(job, f, t, d.dwFileAttributes, ((uint64_t)d.nFileSizeHigh << 32) | d.nFileSizeLow, replace, depth + 1, covered);
        free(f);
        free(t);
    } while (!stop && FindNextFileW(h, &d));
    FindClose(h);

    Dir *done = malloc(sizeof *done);
    if (done) {
        done->from = _wcsdup(from);
        done->to = _wcsdup(to);
        // Appended at the head: a parent finishes after its children and so ends up before them.
        done->next = job->dirs;
        job->dirs = done;
    }
}

static void settle_folders(Job *job) {
    Dir *turned = NULL;
    while (job->dirs) { Dir *d = job->dirs; job->dirs = d->next; d->next = turned; turned = d; }
    while (turned) {
        Dir *d = turned;
        turned = d->next;
        WIN32_FILE_ATTRIBUTE_DATA a;
        if (d->from && d->to && GetFileAttributesExW(d->from, GetFileExInfoStandard, &a)) {
            HANDLE h = CreateFileW(d->to, FILE_WRITE_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                   NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
            if (h != INVALID_HANDLE_VALUE) {
                SetFileTime(h, &a.ftCreationTime, &a.ftLastAccessTime, &a.ftLastWriteTime);
                CloseHandle(h);
            }
            SetFileAttributesW(d->to, a.dwFileAttributes & (FILE_ATTRIBUTE_HIDDEN | FILE_ATTRIBUTE_SYSTEM |
                                                           FILE_ATTRIBUTE_READONLY) ? a.dwFileAttributes : FILE_ATTRIBUTE_NORMAL);
            if (job->move && !stop) {
                SetFileAttributesW(d->from, FILE_ATTRIBUTE_NORMAL);
                RemoveDirectoryW(d->from);
            }
        }
        free(d->from);
        free(d->to);
        free(d);
    }
}

static int spins(const wchar_t *path) {
    wchar_t root[MAX_PATH], volume[64];
    if (!GetVolumePathNameW(path, root, MAX_PATH) || !GetVolumeNameForVolumeMountPointW(root, volume, 64)) return 0;
    size_t n = wcslen(volume);
    if (n && volume[n - 1] == L'\\') volume[n - 1] = 0;
    HANDLE h = CreateFileW(volume, 0, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING, 0, NULL);
    if (h == INVALID_HANDLE_VALUE) return 0;
    STORAGE_PROPERTY_QUERY q = { StorageDeviceSeekPenaltyProperty, PropertyStandardQuery, { 0 } };
    DEVICE_SEEK_PENALTY_DESCRIPTOR r = { 0 };
    DWORD got = 0;
    int yes = DeviceIoControl(h, IOCTL_STORAGE_QUERY_PROPERTY, &q, sizeof q, &r, sizeof r, &got, NULL) && r.IncursSeekPenalty;
    CloseHandle(h);
    return yes;
}

static int inside(const wchar_t *path, const wchar_t *folder) {
    size_t n = wcslen(folder);
    return !_wcsnicmp(path, folder, n) && (path[n] == L'\\' || path[n] == 0);
}

static DWORD WINAPI run(void *arg) {
    Job *job = arg;
    wchar_t *dest = long_path(job->dest);

    int clashes = 0;
    for (const wchar_t *s = job->sources; dest && *s; s += wcslen(s) + 1) {
        wchar_t *from = long_path(s), *to = from ? join(dest, base_of(from)) : NULL;
        if (to && _wcsicmp(from, to) && exists(to, NULL)) clashes++;
        free(from);
        free(to);
    }
    int policy = preset;
    int walking = 1;
    if (clashes && policy == ASK) {
        wchar_t text[320];
        _snwprintf(text, 319, L"%d item%ls already here.\n\nYes: replace (folders are merged)\nNo: keep both\nCancel: do nothing",
                   clashes, clashes == 1 ? L" is" : L"s are");
        text[319] = 0;
        int a = MessageBoxW(blood_bf_window(), text, job->move ? L"Move" : L"Copy",
                            MB_YESNOCANCEL | MB_ICONWARNING | MB_DEFBUTTON2);
        policy = a == IDYES ? REPLACE : a == IDNO ? KEEP_BOTH : -1;
    }

    if (!dest) fail_text(job->dest, L"the destination cannot be opened");
    else if (policy >= 0) {
        int threads = spins(dest) || spins(job->sources) ? 1 : WORKERS;
        HANDLE pool[WORKERS];
        int made = 0;
        for (int i = 0; i < threads; i++) {
            pool[made] = CreateThread(NULL, 0, worker, job, 0, NULL);
            if (pool[made]) made++;
        }
        if (!made) fail_code(job->dest, ERROR_NOT_ENOUGH_MEMORY);

        for (const wchar_t *s = job->sources; made && !stop && *s; s += wcslen(s) + 1) {
            wchar_t *from = long_path(s);
            const wchar_t *name = from ? base_of(from) : L"";
            WIN32_FILE_ATTRIBUTE_DATA a;
            if (!from || !*name || !GetFileAttributesExW(from, GetFileExInfoStandard, &a)) {
                fail_text(s, L"is not there any more");
                free(from);
                continue;
            }
            int folder = (a.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
            wchar_t *to = join(dest, name);
            int here = to && !_wcsicmp(from, to);
            int replace = 0;
            if (folder && inside(dest, from)) {
                fail_text(from, L"a folder cannot go inside itself");
                free(to);
                to = NULL;
            } else if (here && job->move) {
                free(to);
                to = NULL;
            } else if (here || (to && exists(to, NULL) && policy != REPLACE)) {
                free(to);
                to = free_target(dest, name, folder, here);
                if (!to) fail_text(from, L"no free name");
            } else {
                replace = policy == REPLACE;
            }
            if (to) {
                job->has_root = 0;
                walk(job, from, to, a.dwFileAttributes, ((uint64_t)a.nFileSizeHigh << 32) | a.nFileSizeLow, replace, 0, 0);
            }
            free(to);
            free(from);
        }
        EnterCriticalSection(&job->lock);
        job->closed = 1;
        WakeAllConditionVariable(&job->more);
        LeaveCriticalSection(&job->lock);
        InterlockedDecrement(&scanning);
        walking = 0;
        for (int i = 0; i < made; i++) {
            WaitForSingleObject(pool[i], INFINITE);
            CloseHandle(pool[i]);
        }
        settle_folders(job);
    }
    if (walking) InterlockedDecrement(&scanning);
    free(dest);
    free(job->sources);
    free(job->dest);
    DeleteCriticalSection(&job->lock);
    if (job->large) CloseHandle(job->large);
    free(job);
    InterlockedDecrement(&blood_bf_pending_jobs);
    return 0;
}

int blood_bf_copy_start(wchar_t *sources, wchar_t *dest, int move) {
    Job *job = calloc(1, sizeof *job);
    if (!job) { free(sources); free(dest); return 1; }
    job->sources = sources;
    job->dest = dest;
    job->move = move;
    InitializeCriticalSection(&job->lock);
    InitializeConditionVariable(&job->more);
    InitializeConditionVariable(&job->room);
    job->large = CreateSemaphoreW(NULL, LARGE_AT_ONCE, LARGE_AT_ONCE, NULL);
    if (InterlockedIncrement(&blood_bf_pending_jobs) == 1) {
        bytes_done = bytes_total = 0;
        files_done = files_total = errors = stop = 0;
        paused = 0;
        first_error[0] = 0;
        started = GetTickCount64();
    }
    InterlockedIncrement(&scanning);
    HANDLE t = CreateThread(NULL, 0, run, job, 0, NULL);
    if (!t) {
        InterlockedDecrement(&scanning);
        InterlockedDecrement(&blood_bf_pending_jobs);
        DeleteCriticalSection(&job->lock);
        if (job->large) CloseHandle(job->large);
        free(job);
        free(sources);
        free(dest);
        return 1;
    }
    CloseHandle(t);
    return 0;
}

uint64_t blood_bf_copy_bytes(void) { return (uint64_t)bytes_done; }
uint64_t blood_bf_copy_total(void) { return (uint64_t)bytes_total; }
uint32_t blood_bf_copy_files(void) { return (uint32_t)files_done; }
uint32_t blood_bf_copy_count(void) { return (uint32_t)files_total; }
uint32_t blood_bf_copy_scanning(void) { return scanning > 0; }
uint32_t blood_bf_copy_errors(void) { return (uint32_t)errors; }
uint32_t blood_bf_copy_stopped(void) { return (uint32_t)stop; }
uint64_t blood_bf_copy_ms(void) { return GetTickCount64() - started; }
uint32_t blood_bf_copy_error_len(void) { return (uint32_t)strlen(first_error); }
uint32_t blood_bf_copy_error_byte(uint32_t i) { return i < sizeof first_error ? (uint8_t)first_error[i] : 0; }
void blood_bf_copy_cancel(void) { InterlockedExchange(&stop, 1); }
uint32_t blood_bf_copy_pause(uint32_t on) { InterlockedExchange(&paused, on != 0); return (uint32_t)paused; }
void blood_bf_copy_options(uint32_t verify, uint32_t mb) {
    InterlockedExchange(&checking, verify != 0);
    InterlockedExchange(&limit_mb, (LONG)mb);
}
void blood_bf_copy_conflicts(uint32_t answer) { preset = (LONG)answer; }

void blood_bf_copy_finish(void) {
    if (blood_bf_pending_jobs > 0 &&
        MessageBoxW(NULL, L"Files are still being copied or moved.\n\nYes: stop now\nNo: finish in the background",
                    L"Bloodyfiles", MB_YESNO | MB_ICONQUESTION | MB_DEFBUTTON2 | MB_SETFOREGROUND) == IDYES)
        InterlockedExchange(&stop, 1);
    // With the window gone nothing could resume a paused copy, and this would wait forever.
    InterlockedExchange(&paused, 0);
    while (blood_bf_pending_jobs > 0) Sleep(50);
}
