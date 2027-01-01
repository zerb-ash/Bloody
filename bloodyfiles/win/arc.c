#include <windows.h>
#include <shellapi.h>
#include <shlobj.h>
#include <initguid.h>
#include <virtdisk.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

struct archive;
struct archive_entry;
#define AR_EOF 1
#define AR_OK 0
#define AR_WARN (-20)
#define AE_REG 0100000
#define AE_DIR 0040000
#define AE_KIND 0170000

#define CALLS(X) \
    X(struct archive *, archive_read_new, (void)) \
    X(int, archive_read_support_format_all, (struct archive *)) \
    X(int, archive_read_support_filter_all, (struct archive *)) \
    X(int, archive_read_set_options, (struct archive *, const char *)) \
    X(int, archive_read_open_filename_w, (struct archive *, const wchar_t *, size_t)) \
    X(int, archive_read_next_header, (struct archive *, struct archive_entry **)) \
    X(int, archive_read_data_block, (struct archive *, const void **, size_t *, int64_t *)) \
    X(int, archive_read_has_encrypted_entries, (struct archive *)) \
    X(int, archive_read_free, (struct archive *)) \
    X(struct archive *, archive_write_new, (void)) \
    X(int, archive_write_set_format_zip, (struct archive *)) \
    X(int, archive_write_set_format_7zip, (struct archive *)) \
    X(int, archive_write_set_format_pax_restricted, (struct archive *)) \
    X(int, archive_write_add_filter_gzip, (struct archive *)) \
    X(int, archive_write_add_filter_bzip2, (struct archive *)) \
    X(int, archive_write_add_filter_xz, (struct archive *)) \
    X(int, archive_write_add_filter_zstd, (struct archive *)) \
    X(int, archive_write_set_options, (struct archive *, const char *)) \
    X(int, archive_write_open_filename_w, (struct archive *, const wchar_t *)) \
    X(int, archive_write_header, (struct archive *, struct archive_entry *)) \
    X(int64_t, archive_write_data, (struct archive *, const void *, size_t)) \
    X(int, archive_write_close, (struct archive *)) \
    X(int, archive_write_free, (struct archive *)) \
    X(struct archive_entry *, archive_entry_new, (void)) \
    X(void, archive_entry_free, (struct archive_entry *)) \
    X(const wchar_t *, archive_entry_pathname_w, (struct archive_entry *)) \
    X(const char *, archive_entry_pathname, (struct archive_entry *)) \
    X(const char *, archive_entry_pathname_utf8, (struct archive_entry *)) \
    X(int, archive_entry_update_pathname_utf8, (struct archive_entry *, const char *)) \
    X(void, archive_entry_set_size, (struct archive_entry *, int64_t)) \
    X(int64_t, archive_entry_size, (struct archive_entry *)) \
    X(void, archive_entry_set_filetype, (struct archive_entry *, unsigned int)) \
    X(unsigned short, archive_entry_filetype, (struct archive_entry *)) \
    X(void, archive_entry_set_perm, (struct archive_entry *, unsigned short)) \
    X(void, archive_entry_set_mtime, (struct archive_entry *, int64_t, long)) \
    X(int64_t, archive_entry_mtime, (struct archive_entry *)) \
    X(int, archive_entry_is_encrypted, (struct archive_entry *)) \
    X(const char *, archive_entry_symlink, (struct archive_entry *)) \
    X(const char *, archive_entry_hardlink, (struct archive_entry *))

#define DECLARE(r, name, args) static r (*p_##name) args;
CALLS(DECLARE)
#define RESOLVE(r, name, args) if (!(p_##name = (void *)GetProcAddress(dll, #name))) return FALSE;

static BOOL CALLBACK load(PINIT_ONCE once, PVOID param, PVOID *context) {
    (void)once; (void)param; (void)context;
    HMODULE dll = LoadLibraryExW(L"archiveint.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!dll) return FALSE;
    CALLS(RESOLVE)
    return TRUE;
}
static int ready(void) {
    static INIT_ONCE once = INIT_ONCE_STATIC_INIT;
    return InitOnceExecuteOnce(&once, load, NULL, NULL);
}

typedef struct {
    volatile LONG state, locked, lossy;
    int op;
    wchar_t *a, *b;
    char *out;
    uint32_t len, room;
} Job;
static Job *jobs[2];

static wchar_t *wide(const uint8_t *s, size_t len) {
    int n = len ? MultiByteToWideChar(CP_UTF8, 0, (const char *)s, (int)len, NULL, 0) : 0;
    wchar_t *w = calloc((size_t)n + 1, sizeof *w);
    if (w && n) MultiByteToWideChar(CP_UTF8, 0, (const char *)s, (int)len, w, n);
    return w;
}

static wchar_t *join(const wchar_t *a, const wchar_t *b) {
    size_t n = wcslen(a), m = wcslen(b);
    wchar_t *w = malloc((n + m + 3) * sizeof *w);
    if (!w) return NULL;
    memcpy(w, a, n * sizeof *w);
    if (n && w[n - 1] != L'\\') w[n++] = L'\\';
    memcpy(w + n, b, (m + 1) * sizeof *w);
    return w;
}

static wchar_t *entry_name(struct archive_entry *e) {
    const wchar_t *w = p_archive_entry_pathname_w(e);
    if (w) return _wcsdup(w);
    const char *u = p_archive_entry_pathname_utf8(e);
    UINT page = CP_UTF8;
    if (!u) { u = p_archive_entry_pathname(e); page = CP_OEMCP; }
    if (!u) return NULL;
    // An old ZIP may hold UTF-8 without saying so.
    if (page == CP_OEMCP && MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, u, -1, NULL, 0)) page = CP_UTF8;
    int n = MultiByteToWideChar(page, 0, u, -1, NULL, 0);
    wchar_t *out = n > 0 ? malloc((size_t)n * sizeof *out) : NULL;
    if (out) MultiByteToWideChar(page, 0, u, -1, out, n);
    return out;
}

static int contained(wchar_t *name) {
    wchar_t *out = name;
    const wchar_t *p = name;
    while (*p) {
        while (*p == L'/' || *p == L'\\') p++;
        const wchar_t *end = p;
        while (*end && *end != L'/' && *end != L'\\') end++;
        size_t n = (size_t)(end - p);
        if (!n) break;
        if (n == 1 && p[0] == L'.') { p = end; continue; }
        if (n == 2 && p[0] == L'.' && p[1] == L'.') return 0;
        for (size_t k = 0; k < n; k++) if (p[k] < 32 || wcschr(L":*?\"<>|", p[k])) return 0;
        if (p[n - 1] == L'.' || p[n - 1] == L' ') return 0;
        if (out != name) *out++ = L'\\';
        memmove(out, p, n * sizeof *out);
        out += n;
        p = end;
    }
    *out = 0;
    return 1;
}

static struct archive *open_read(const wchar_t *path) {
    struct archive *a = p_archive_read_new();
    if (!a) return NULL;
    p_archive_read_support_format_all(a);
    p_archive_read_support_filter_all(a);
    if (p_archive_read_open_filename_w(a, path, 1 << 16) != AR_OK) { p_archive_read_free(a); return NULL; }
    return a;
}

static void unpack(Job *j) {
    struct archive *a = open_read(j->a);
    if (!a) { j->state = 3; return; }
    SHCreateDirectoryExW(NULL, j->b, NULL);
    struct archive_entry *e;
    int r, ok = 1;
    while (ok && ((r = p_archive_read_next_header(a, &e)) == AR_OK || r == AR_WARN)) {
        if (p_archive_entry_is_encrypted(e)) { j->locked = 1; ok = 0; break; }
        wchar_t *name = entry_name(e);
        unsigned kind = p_archive_entry_filetype(e) & AE_KIND;
        if (!name || (kind != AE_REG && kind != AE_DIR) || p_archive_entry_symlink(e) || p_archive_entry_hardlink(e) || !contained(name)) {
            j->lossy = 1;
            free(name);
            continue;
        }
        if (!name[0]) { free(name); continue; }
        wchar_t *to = join(j->b, name);
        free(name);
        if (!to) { ok = 0; break; }
        if (kind == AE_DIR) {
            SHCreateDirectoryExW(NULL, to, NULL);
            free(to);
            continue;
        }
        wchar_t *cut = wcsrchr(to, L'\\');
        *cut = 0;
        SHCreateDirectoryExW(NULL, to, NULL);
        *cut = L'\\';
        HANDLE f = CreateFileW(to, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (f == INVALID_HANDLE_VALUE) {
            j->lossy = 1;
            free(to);
            continue;
        }
        const void *block;
        size_t size;
        int64_t at;
        int got;
        while ((got = p_archive_read_data_block(a, &block, &size, &at)) == AR_OK || got == AR_WARN) {
            LARGE_INTEGER to_at;
            to_at.QuadPart = at;
            DWORD put = 0;
            if (!SetFilePointerEx(f, to_at, NULL, FILE_BEGIN) || !WriteFile(f, block, (DWORD)size, &put, NULL) || put != size) { ok = 0; break; }
        }
        if (got != AR_EOF) ok = 0;
        int64_t when = p_archive_entry_mtime(e);
        if (when > 0) {
            ULARGE_INTEGER t;
            t.QuadPart = (uint64_t)(when + 11644473600ll) * 10000000ull;
            FILETIME ft = { t.LowPart, t.HighPart };
            SetFileTime(f, NULL, NULL, &ft);
        }
        CloseHandle(f);
        free(to);
    }
    if (ok && r != AR_EOF) ok = 0;
    if (p_archive_read_has_encrypted_entries(a) == 1) { j->locked = 1; ok = 0; }
    p_archive_read_free(a);
    j->state = ok ? 2 : 3;
}

static void say(Job *j, const wchar_t *line) {
    int n = WideCharToMultiByte(CP_UTF8, 0, line, -1, NULL, 0, NULL, NULL);
    if (n < 2 || j->len + n > 200000) return;
    if (j->len + n > j->room) {
        uint32_t room = (j->len + n) * 2 + 4096;
        char *more = realloc(j->out, room);
        if (!more) return;
        j->out = more;
        j->room = room;
    }
    WideCharToMultiByte(CP_UTF8, 0, line, -1, j->out + j->len, n, NULL, NULL);
    j->len += n;
    j->out[j->len - 1] = '\n';
}

static void list(Job *j) {
    struct archive *a = open_read(j->a);
    if (!a) { j->state = 3; return; }
    struct archive_entry *e;
    int r;
    while (((r = p_archive_read_next_header(a, &e)) == AR_OK || r == AR_WARN) && j->len < 190000) {
        wchar_t *name = entry_name(e);
        if (name) say(j, name);
        free(name);
    }
    int ok = r == AR_EOF || j->len > 0;
    p_archive_read_free(a);
    j->state = ok ? 2 : 3;
}

static int ends(const wchar_t *s, const wchar_t *tail) {
    size_t n = wcslen(s), m = wcslen(tail);
    return n >= m && !_wcsicmp(s + n - m, tail);
}

static struct archive *writer(const wchar_t *name) {
    int zip = ends(name, L".zip"), seven = ends(name, L".7z");
    int gz = ends(name, L".tar.gz") || ends(name, L".tgz"), bz = ends(name, L".tar.bz2") || ends(name, L".tbz2");
    int xz = ends(name, L".tar.xz") || ends(name, L".txz"), zst = ends(name, L".tar.zst");
    if (!zip && !seven && !gz && !bz && !xz && !zst && !ends(name, L".tar")) return NULL;
    struct archive *a = p_archive_write_new();
    if (!a) return NULL;
    int r;
    if (zip) { r = p_archive_write_set_format_zip(a); if (r == AR_OK) p_archive_write_set_options(a, "hdrcharset=UTF-8"); }
    else if (seven) r = p_archive_write_set_format_7zip(a);
    else r = p_archive_write_set_format_pax_restricted(a);
    if (r == AR_OK && gz) r = p_archive_write_add_filter_gzip(a);
    if (r == AR_OK && bz) r = p_archive_write_add_filter_bzip2(a);
    if (r == AR_OK && xz) r = p_archive_write_add_filter_xz(a);
    if (r == AR_OK && zst) r = p_archive_write_add_filter_zstd(a);
    if (r != AR_OK && r != AR_WARN) { p_archive_write_free(a); return NULL; }
    return a;
}

static int add(struct archive *a, const wchar_t *path, const wchar_t *name, const wchar_t *skip, int depth) {
    WIN32_FILE_ATTRIBUTE_DATA d;
    if (depth > 64 || !GetFileAttributesExW(path, GetFileExInfoStandard, &d)) return 0;
    if (skip && !_wcsicmp(path, skip)) return 1;
    if (d.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT && d.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) return 1;
    int folder = (d.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
    int n = WideCharToMultiByte(CP_UTF8, 0, name, -1, NULL, 0, NULL, NULL);
    char *utf = n > 0 ? malloc((size_t)n + 1) : NULL;
    if (!utf) return 0;
    WideCharToMultiByte(CP_UTF8, 0, name, -1, utf, n, NULL, NULL);
    for (char *c = utf; *c; c++) if (*c == '\\') *c = '/';
    struct archive_entry *e = p_archive_entry_new();
    int ok = e != NULL;
    HANDLE f = INVALID_HANDLE_VALUE;
    if (ok && !folder) {
        f = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_FLAG_SEQUENTIAL_SCAN, NULL);
        ok = f != INVALID_HANDLE_VALUE;
    }
    if (ok) {
        uint64_t size = folder ? 0 : ((uint64_t)d.nFileSizeHigh << 32) | d.nFileSizeLow;
        uint64_t when = ((uint64_t)d.ftLastWriteTime.dwHighDateTime << 32) | d.ftLastWriteTime.dwLowDateTime;
        p_archive_entry_update_pathname_utf8(e, utf);
        p_archive_entry_set_filetype(e, folder ? AE_DIR : AE_REG);
        p_archive_entry_set_perm(e, folder ? 0755 : 0644);
        p_archive_entry_set_size(e, (int64_t)size);
        p_archive_entry_set_mtime(e, (int64_t)(when / 10000000ull) - 11644473600ll, 0);
        int r = p_archive_write_header(a, e);
        ok = r == AR_OK || r == AR_WARN;
        if (ok && !folder) {
            uint8_t *buffer = malloc(1 << 16);
            DWORD got = 0;
            uint64_t done = 0;
            ok = buffer != NULL;
            while (ok && done < size) {
                if (!ReadFile(f, buffer, 1 << 16, &got, NULL) || !got || p_archive_write_data(a, buffer, got) < 0) ok = 0;
                done += got;
            }
            free(buffer);
        }
    }
    if (f != INVALID_HANDLE_VALUE) CloseHandle(f);
    if (e) p_archive_entry_free(e);
    free(utf);
    if (!ok || !folder) return ok;
    wchar_t *pattern = join(path, L"*");
    WIN32_FIND_DATAW item;
    HANDLE h = pattern ? FindFirstFileW(pattern, &item) : INVALID_HANDLE_VALUE;
    free(pattern);
    if (h == INVALID_HANDLE_VALUE) return 0;
    do {
        if (!wcscmp(item.cFileName, L".") || !wcscmp(item.cFileName, L"..")) continue;
        wchar_t *inner = join(path, item.cFileName), *under = join(name, item.cFileName);
        ok = inner && under && add(a, inner, under, skip, depth + 1);
        free(inner);
        free(under);
    } while (ok && FindNextFileW(h, &item));
    FindClose(h);
    return ok;
}

static int recycle(const wchar_t *path) {
    size_t n = wcslen(path);
    wchar_t *twice = calloc(n + 2, sizeof *twice);
    if (!twice) return 0;
    memcpy(twice, path, n * sizeof *twice);
    SHFILEOPSTRUCTW op = { 0 };
    op.wFunc = FO_DELETE;
    op.pFrom = twice;
    op.fFlags = FOF_ALLOWUNDO | FOF_NOCONFIRMATION | FOF_SILENT | FOF_WANTNUKEWARNING;
    int ok = !SHFileOperationW(&op) && !op.fAnyOperationsAborted;
    free(twice);
    return ok;
}

static int stamp_of(const wchar_t *path, WIN32_FILE_ATTRIBUTE_DATA *d) { return GetFileAttributesExW(path, GetFileExInfoStandard, d); }

static void rewrite(Job *j) {
    WIN32_FILE_ATTRIBUTE_DATA before, after;
    wchar_t *fresh = malloc((wcslen(j->a) + 16) * sizeof *fresh);
    struct archive *a = writer(j->a);
    int ok = fresh && a && stamp_of(j->a, &before);
    if (ok) {
        wcscpy(fresh, j->a);
        wcscat(fresh, L".bfnew");
        ok = p_archive_write_open_filename_w(a, fresh) == AR_OK;
    }
    if (ok) {
        wchar_t *pattern = join(j->b, L"*");
        WIN32_FIND_DATAW item;
        HANDLE h = pattern ? FindFirstFileW(pattern, &item) : INVALID_HANDLE_VALUE;
        free(pattern);
        ok = h != INVALID_HANDLE_VALUE;
        if (ok) {
            do {
                if (!wcscmp(item.cFileName, L".") || !wcscmp(item.cFileName, L"..")) continue;
                wchar_t *inner = join(j->b, item.cFileName);
                ok = inner && add(a, inner, item.cFileName, NULL, 0);
                free(inner);
            } while (ok && FindNextFileW(h, &item));
            FindClose(h);
        }
        if (p_archive_write_close(a) != AR_OK) ok = 0;
    }
    if (a) p_archive_write_free(a);
    if (ok) ok = stamp_of(j->a, &after) && !CompareFileTime(&before.ftLastWriteTime, &after.ftLastWriteTime) &&
                 before.nFileSizeLow == after.nFileSizeLow && before.nFileSizeHigh == after.nFileSizeHigh;
    if (ok) ok = recycle(j->a) && MoveFileW(fresh, j->a);
    else if (fresh) DeleteFileW(fresh);
    free(fresh);
    j->state = ok ? 2 : 3;
}

static void pack(Job *j) {
    struct archive *a = writer(j->a);
    int ok = a && GetFileAttributesW(j->a) == INVALID_FILE_ATTRIBUTES && p_archive_write_open_filename_w(a, j->a) == AR_OK;
    if (ok) {
        for (wchar_t *p = j->b; ok && *p;) {
            wchar_t *end = wcschr(p, L'\n');
            if (end) *end = 0;
            const wchar_t *name = wcsrchr(p, L'\\');
            if (name && name[1]) ok = add(a, p, name + 1, j->a, 0);
            if (!end) break;
            p = end + 1;
        }
        if (p_archive_write_close(a) != AR_OK) ok = 0;
        if (!ok) DeleteFileW(j->a);
    }
    if (a) p_archive_write_free(a);
    j->state = ok ? 2 : 3;
}

static DWORD WINAPI run(void *arg) {
    Job *j = arg;
    HRESULT com = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
    if (!ready()) j->state = 3;
    else if (j->op == 1) unpack(j);
    else if (j->op == 2) rewrite(j);
    else if (j->op == 3) list(j);
    else pack(j);
    if (SUCCEEDED(com)) CoUninitialize();
    return 0;
}

uint32_t blood_bf_arc_start(uint32_t op, const uint8_t *a, size_t alen, const uint8_t *b, size_t blen) {
    uint32_t slot = op == 3 ? 1 : 0;
    if (jobs[slot] && jobs[slot]->state == 1) {
        if (slot == 0) return 1;
        jobs[slot] = NULL;
    }
    if (jobs[slot]) { free(jobs[slot]->a); free(jobs[slot]->b); free(jobs[slot]->out); free(jobs[slot]); jobs[slot] = NULL; }
    Job *j = calloc(1, sizeof *j);
    if (!j) return 1;
    j->op = (int)op;
    j->a = wide(a, alen);
    j->b = wide(b, blen);
    j->state = 1;
    HANDLE t = j->a && j->b ? CreateThread(NULL, 0, run, j, 0, NULL) : NULL;
    if (!t) { free(j->a); free(j->b); free(j); return 1; }
    CloseHandle(t);
    jobs[slot] = j;
    return 0;
}
uint32_t blood_bf_arc_state(uint32_t slot) { return slot < 2 && jobs[slot] ? (uint32_t)jobs[slot]->state : 0; }
uint32_t blood_bf_arc_locked(void) { return jobs[0] ? (uint32_t)jobs[0]->locked : 0; }
uint32_t blood_bf_arc_lossy(void) { return jobs[0] ? (uint32_t)jobs[0]->lossy : 0; }
uint32_t blood_bf_arc_len(uint32_t slot) { return slot < 2 && jobs[slot] && jobs[slot]->state > 1 ? jobs[slot]->len : 0; }
uint32_t blood_bf_arc_byte(uint32_t slot, uint32_t i) { return i < blood_bf_arc_len(slot) ? (uint8_t)jobs[slot]->out[i] : 0; }

static char iso_letter(HANDLE disk, int tries) {
    wchar_t device[MAX_PATH];
    ULONG size = sizeof device;
    if (GetVirtualDiskPhysicalPath(disk, &size, device)) return 0;
    // \\.\CDROM1 is \Device\CdRom1; the drive letter may take a moment to appear.
    const wchar_t *tail = wcsrchr(device, L'\\');
    while (tail && tries-- > 0) {
        for (wchar_t c = L'D'; c <= L'Z'; c++) {
            wchar_t drive[3] = { c, L':', 0 }, target[MAX_PATH];
            if (!QueryDosDeviceW(drive, target, MAX_PATH)) continue;
            const wchar_t *name = wcsrchr(target, L'\\');
            if (name && !_wcsicmp(name, tail)) return (char)c;
        }
        if (tries) Sleep(50);
    }
    return 0;
}

// Ejecting empties the drive, but it keeps its letter for as long as the image is held open.
static int iso_loaded(char letter) {
    wchar_t root[4] = { (wchar_t)letter, L':', L'\\', 0 };
    DWORD before = 0;
    SetThreadErrorMode(SEM_FAILCRITICALERRORS, &before);
    int yes = GetVolumeInformationW(root, NULL, 0, NULL, NULL, NULL, NULL, 0) != 0;
    SetThreadErrorMode(before, NULL);
    return yes;
}

uint32_t blood_bf_iso_mount(const uint8_t *path, size_t len) {
    static struct { wchar_t *path; HANDLE disk; } done[16];
    static int count;
    wchar_t *w = wide(path, len);
    if (!w) return 0;
    for (int k = count; k-- > 0;) {
        // The others are only looked at when their places are needed.
        int same = !_wcsicmp(done[k].path, w);
        if (!same && count < 16) continue;
        char letter = iso_letter(done[k].disk, 1);
        if (letter && iso_loaded(letter)) {
            if (!same) continue;
            free(w);
            return (uint32_t)letter;
        }
        CloseHandle(done[k].disk);
        free(done[k].path);
        done[k] = done[--count];
    }
    VIRTUAL_STORAGE_TYPE kind = { VIRTUAL_STORAGE_TYPE_DEVICE_ISO, VIRTUAL_STORAGE_TYPE_VENDOR_MICROSOFT };
    HANDLE disk = NULL;
    char letter = 0;
    if (count < 16 && !OpenVirtualDisk(&kind, w, VIRTUAL_DISK_ACCESS_ATTACH_RO | VIRTUAL_DISK_ACCESS_GET_INFO, OPEN_VIRTUAL_DISK_FLAG_NONE, NULL, &disk)) {
        if (!AttachVirtualDisk(disk, NULL, ATTACH_VIRTUAL_DISK_FLAG_READ_ONLY, 0, NULL, NULL)) letter = iso_letter(disk, 40);
        if (!letter) CloseHandle(disk);
    }
    if (letter) { done[count].path = w; done[count++].disk = disk; }
    else free(w);
    return (uint32_t)letter;
}

char *blood_bf_zip_entry(const wchar_t *zip, const wchar_t *wanted, size_t *len) {
    if (!ready()) return NULL;
    struct archive *a = open_read(zip);
    if (!a) return NULL;
    struct archive_entry *e;
    char *out = NULL;
    size_t n = 0;
    int r;
    while (!out && ((r = p_archive_read_next_header(a, &e)) == AR_OK || r == AR_WARN)) {
        wchar_t *name = entry_name(e);
        if (name && !_wcsicmp(name, wanted)) {
            const void *block;
            size_t size, room = 1 << 16;
            int64_t at;
            out = malloc(room + 1);
            while (out && p_archive_read_data_block(a, &block, &size, &at) == AR_OK) {
                if (n + size > (64u << 20)) { free(out); out = NULL; break; }
                if (n + size > room) {
                    room = (n + size) * 2;
                    char *more = realloc(out, room + 1);
                    if (!more) { free(out); out = NULL; break; }
                    out = more;
                }
                memcpy(out + n, block, size);
                n += size;
            }
        }
        free(name);
    }
    p_archive_read_free(a);
    if (out) { out[n] = 0; *len = n; }
    return out;
}

int blood_bf_zip_write(const wchar_t *path, const char *const *names, const char *const *data, const size_t *sizes, int count) {
    if (!ready()) return 0;
    struct archive *a = writer(L"x.zip");
    if (!a) return 0;
    int ok = p_archive_write_open_filename_w(a, path) == AR_OK;
    for (int k = 0; ok && k < count; k++) {
        struct archive_entry *e = p_archive_entry_new();
        if (!e) { ok = 0; break; }
        p_archive_entry_update_pathname_utf8(e, names[k]);
        p_archive_entry_set_filetype(e, AE_REG);
        p_archive_entry_set_perm(e, 0644);
        p_archive_entry_set_size(e, (int64_t)sizes[k]);
        int r = p_archive_write_header(a, e);
        ok = (r == AR_OK || r == AR_WARN) && p_archive_write_data(a, data[k], sizes[k]) == (int64_t)sizes[k];
        p_archive_entry_free(e);
    }
    if (p_archive_write_close(a) != AR_OK) ok = 0;
    p_archive_write_free(a);
    return ok;
}

int blood_bf_unzip(const wchar_t *zip, const wchar_t *dir) {
    if (!ready()) return 0;
    Job j = { 0 };
    j.a = (wchar_t *)zip;
    j.b = (wchar_t *)dir;
    unpack(&j);
    return j.state == 2 && !j.lossy;
}
