#include <windows.h>
#include <ctype.h>
#include <shlobj.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <wchar.h>

#define ROWS 500
typedef struct { uint32_t kind; char *label, *target; } Row;

static SRWLOCK lock = SRWLOCK_INIT;
static Row rows[ROWS];
static uint32_t row_count;
static volatile LONG wanted, running;

#define ROOT 0x7FFFFFFFu
#define FOLDER 0x80000000u
#define MOST_ENTRIES 40000000u
#define CRAWLERS 32

typedef struct { uint32_t parent, name; } Entry;   // the top bit of `parent` marks a folder
typedef struct { Entry *entries; uint32_t count, room; char *pool; size_t len, pool_room; } Index;
static Index live, spare;
static volatile LONG indexing, indexed, stale;
static ULONGLONG indexed_at;
static SRWLOCK index_lock = SRWLOCK_INIT, spare_lock = SRWLOCK_INIT;

static int left_out(const wchar_t *name) {
    return !_wcsicmp(name, L"$Recycle.Bin") || !_wcsicmp(name, L"node_modules") || !_wcsicmp(name, L".git") ||
           !_wcsicmp(name, L"System Volume Information") || !_wcsicmp(name, L"WinSxS");
}

static void utf8(const wchar_t *w, char *out, int room) {
    if (!WideCharToMultiByte(CP_UTF8, 0, w, -1, out, room, NULL, NULL)) out[0] = 0;
}

static int grow(Index *x, uint32_t more, size_t bytes) {
    if (x->count + more > x->room) {
        uint32_t room = x->room * 2 + more + (1u << 18);
        Entry *p = room < MOST_ENTRIES ? realloc(x->entries, (size_t)room * sizeof *p) : NULL;
        if (!p) return 0;
        x->entries = p;
        x->room = room;
    }
    if (x->len + bytes > x->pool_room) {
        size_t room = x->pool_room * 2 + bytes + (1 << 22);
        char *p = room < 0xF0000000u ? realloc(x->pool, room) : NULL;
        if (!p) return 0;
        x->pool = p;
        x->pool_room = room;
    }
    return 1;
}

typedef struct { uint32_t me, depth; wchar_t *path; } CrawlDir;
static CrawlDir *queue;
static uint32_t queued, queue_room, open_folders;
static SRWLOCK queue_lock = SRWLOCK_INIT;
static CONDITION_VARIABLE queue_more = CONDITION_VARIABLE_INIT;
static Index *target;
static SRWLOCK *target_lock;

static void push_folder(uint32_t me, uint32_t depth, wchar_t *path) {
    if (queued == queue_room) {
        uint32_t room = queue_room * 2 + 4096;
        CrawlDir *p = realloc(queue, (size_t)room * sizeof *p);
        if (!p) { free(path); return; }
        queue = p;
        queue_room = room;
    }
    queue[queued++] = (CrawlDir){ me, depth, path };
    open_folders++;
    WakeConditionVariable(&queue_more);
}

typedef struct { char *names; size_t len, room; uint32_t *at, *kind, count, most; wchar_t *subs; size_t sub_len, sub_room; } Batch;

static void read_folder(CrawlDir f, Batch *b) {
    size_t n = wcslen(f.path);
    wchar_t pattern[2100];
    if (n + 4 >= 2048) return;
    wmemcpy(pattern, f.path, n);
    wcscpy(pattern + n, L"\\*");
    WIN32_FIND_DATAW d;
    HANDLE h = FindFirstFileExW(pattern, FindExInfoBasic, &d, FindExSearchNameMatch, NULL, FIND_FIRST_EX_LARGE_FETCH);
    if (h == INVALID_HANDLE_VALUE) return;
    b->len = 0;
    b->count = 0;
    b->sub_len = 0;
    do {
        if (d.cFileName[0] == L'.' && (!d.cFileName[1] || (d.cFileName[1] == L'.' && !d.cFileName[2]))) continue;
        if (left_out(d.cFileName)) continue;
        if (b->count == b->most) {
            uint32_t most = b->most * 2 + 512;
            uint32_t *at = realloc(b->at, most * sizeof *at), *kind = realloc(b->kind, most * sizeof *kind);
            if (at) b->at = at;
            if (kind) b->kind = kind;
            if (!at || !kind) break;
            b->most = most;
        }
        if (b->len + 1024 > b->room) {
            size_t room = b->room * 2 + 65536;
            char *p = realloc(b->names, room);
            if (!p) break;
            b->names = p;
            b->room = room;
        }
        int got = WideCharToMultiByte(CP_UTF8, 0, d.cFileName, -1, b->names + b->len, 1024, NULL, NULL);
        if (got <= 0) continue;
        int folder = (d.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
        int enter = folder && !(d.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) && f.depth < 64;
        b->at[b->count] = (uint32_t)b->len;
        b->kind[b->count] = (uint32_t)folder | (enter ? 2u : 0u);
        b->count++;
        b->len += (size_t)got;
        if (enter) {
            size_t m = wcslen(d.cFileName) + 1;
            if (b->sub_len + m > b->sub_room) {
                size_t room = b->sub_room * 2 + 8192;
                wchar_t *p = realloc(b->subs, room * sizeof *p);
                if (!p) { b->kind[b->count - 1] &= ~2u; continue; }
                b->subs = p;
                b->sub_room = room;
            }
            wmemcpy(b->subs + b->sub_len, d.cFileName, m);
            b->sub_len += m;
        }
    } while (FindNextFileW(h, &d));
    FindClose(h);
    if (!b->count) return;

    AcquireSRWLockExclusive(target_lock);
    Index *x = target;
    uint32_t first = x->count;
    int fits = grow(x, b->count, b->len);
    if (fits) {
        uint32_t base = (uint32_t)x->len;
        memcpy(x->pool + x->len, b->names, b->len);
        x->len += b->len;
        for (uint32_t i = 0; i < b->count; i++)
            x->entries[x->count++] = (Entry){ f.me | (b->kind[i] & 1 ? FOLDER : 0), base + b->at[i] };
    }
    ReleaseSRWLockExclusive(target_lock);
    if (!fits || !b->sub_len) return;

    AcquireSRWLockExclusive(&queue_lock);
    const wchar_t *sub = b->subs;
    for (uint32_t i = 0; i < b->count; i++) {
        if (!(b->kind[i] & 2)) continue;
        size_t m = wcslen(sub);
        if (n + m + 4 < 2048) {
            wchar_t *path = malloc((n + m + 2) * sizeof *path);
            if (path) {
                wmemcpy(path, f.path, n);
                path[n] = L'\\';
                wmemcpy(path + n + 1, sub, m + 1);
                push_folder(first + i, f.depth + 1, path);
            }
        }
        sub += m + 1;
    }
    ReleaseSRWLockExclusive(&queue_lock);
}

static DWORD WINAPI crawler(void *arg) {
    (void)arg;
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_BELOW_NORMAL);
    Batch b = { 0 };
    AcquireSRWLockExclusive(&queue_lock);
    for (;;) {
        while (!queued && open_folders) SleepConditionVariableSRW(&queue_more, &queue_lock, INFINITE, 0);
        if (!queued) break;
        // Newest first: the queue stays short when folders are walked deep before wide.
        CrawlDir f = queue[--queued];
        ReleaseSRWLockExclusive(&queue_lock);
        read_folder(f, &b);
        free(f.path);
        AcquireSRWLockExclusive(&queue_lock);
        if (!--open_folders) WakeAllConditionVariable(&queue_more);
    }
    ReleaseSRWLockExclusive(&queue_lock);
    free(b.names);
    free(b.at);
    free(b.kind);
    free(b.subs);
    return 0;
}

static int index_file(wchar_t *out, int make) {
    wchar_t temp[MAX_PATH];
    if (!GetTempPathW(MAX_PATH, temp)) return 0;
    _snwprintf(out, 599, L"%lsBloodyfiles", temp);
    if (make) CreateDirectoryW(out, NULL);
    _snwprintf(out, 599, L"%lsBloodyfiles\\index.bin", temp);
    out[599] = 0;
    return 1;
}

typedef struct { uint32_t magic, count; uint64_t len; } Head;
#define MAGIC 0x31584642u

static void save_index(const Index *x) {
    wchar_t path[600], part[640];
    if (!x->count || !index_file(path, 1)) return;
    _snwprintf(part, 639, L"%ls.%lu", path, GetCurrentProcessId());
    part[639] = 0;
    FILE *f = _wfopen(part, L"wb");
    if (!f) return;
    Head h = { MAGIC, x->count, x->len };
    int ok = fwrite(&h, sizeof h, 1, f) == 1 && fwrite(x->entries, sizeof *x->entries, x->count, f) == x->count &&
             fwrite(x->pool, 1, x->len, f) == x->len;
    ok = !fclose(f) && ok;
    if (!ok || !MoveFileExW(part, path, MOVEFILE_REPLACE_EXISTING)) DeleteFileW(part);
}

static int load_index(Index *x) {
    wchar_t path[600];
    if (!index_file(path, 0)) return 0;
    FILE *f = _wfopen(path, L"rb");
    if (!f) return 0;
    Head h;
    int ok = fread(&h, sizeof h, 1, f) == 1 && h.magic == MAGIC && h.count && h.count < MOST_ENTRIES &&
             h.len && h.len < 0xF0000000u && grow(x, h.count, (size_t)h.len);
    ok = ok && fread(x->entries, sizeof *x->entries, h.count, f) == h.count && fread(x->pool, 1, (size_t)h.len, f) == h.len;
    fclose(f);
    ok = ok && !x->pool[h.len - 1];
    // A folder is always listed before what is in it, so a path can be followed back safely.
    for (uint32_t i = 0; ok && i < h.count; i++) {
        uint32_t up = x->entries[i].parent & ROOT;
        ok = x->entries[i].name < h.len && (up == ROOT || up < i);
    }
    if (ok) { x->count = h.count; x->len = (size_t)h.len; }
    return ok;
}

static DWORD WINAPI build(void *arg) {
    (void)arg;
    SetThreadPriority(GetCurrentThread(), THREAD_PRIORITY_BELOW_NORMAL);
    if (!indexed) {
        AcquireSRWLockExclusive(&index_lock);
        if (load_index(&live)) indexed = 1;
        ReleaseSRWLockExclusive(&index_lock);
    }
    int fresh = !indexed;
    target = fresh ? &live : &spare;
    target_lock = fresh ? &index_lock : &spare_lock;
    AcquireSRWLockExclusive(target_lock);
    target->count = 0;
    target->len = 0;
    ReleaseSRWLockExclusive(target_lock);
    DWORD drives = GetLogicalDrives();
    AcquireSRWLockExclusive(&queue_lock);
    for (int i = 0; i < 26; i++) {
        wchar_t root[4] = { (wchar_t)(L'A' + i), L':', L'\\', 0 };
        if (!(drives >> i & 1) || GetDriveTypeW(root) != DRIVE_FIXED) continue;
        root[2] = 0;
        AcquireSRWLockExclusive(target_lock);
        uint32_t at = target->count;
        if (grow(target, 1, 3)) {
            char name[3] = { (char)('A' + i), ':', 0 };
            memcpy(target->pool + target->len, name, 3);
            target->entries[target->count++] = (Entry){ ROOT | FOLDER, (uint32_t)target->len };
            target->len += 3;
            wchar_t *path = _wcsdup(root);
            if (path) push_folder(at, 0, path);
        }
        ReleaseSRWLockExclusive(target_lock);
    }
    ReleaseSRWLockExclusive(&queue_lock);
    HANDLE threads[CRAWLERS];
    int started = 0;
    for (int i = 0; i < CRAWLERS; i++)
        if ((threads[started] = CreateThread(NULL, 0, crawler, NULL, 0, NULL))) started++;
    if (started) WaitForMultipleObjects((DWORD)started, threads, TRUE, INFINITE);
    else crawler(NULL);
    for (int i = 0; i < started; i++) CloseHandle(threads[i]);
    free(queue);
    queue = NULL;
    queue_room = 0;
    if (!fresh) {
        AcquireSRWLockExclusive(&index_lock);
        Index old = live;
        live = spare;
        spare = (Index){ 0 };
        ReleaseSRWLockExclusive(&index_lock);
        free(old.entries);
        free(old.pool);
    }
    indexed_at = GetTickCount64();
    stale = 0;
    indexed = 1;
    // Only this thread changes the index, so it can be read here without the lock.
    save_index(&live);
    indexing = 0;
    return 0;
}

static void index_wanted(void) {
    if ((!indexed || stale || GetTickCount64() - indexed_at > 600000) && !InterlockedCompareExchange(&indexing, 1, 0)) {
        HANDLE t = CreateThread(NULL, 0, build, NULL, 0, NULL);
        if (t) CloseHandle(t); else indexing = 0;
    }
}

static void clear_rows(void) {
    for (uint32_t i = 0; i < row_count; i++) { free(rows[i].label); free(rows[i].target); }
    row_count = 0;
}

static void give(LONG stamp, uint32_t kind, const char *label, const char *target_path) {
    AcquireSRWLockExclusive(&lock);
    if (stamp == wanted && row_count < ROWS) {
        rows[row_count].kind = kind;
        rows[row_count].label = _strdup(label);
        rows[row_count].target = _strdup(target_path);
        if (rows[row_count].label && rows[row_count].target) row_count++;
    }
    ReleaseSRWLockExclusive(&lock);
}

static int has(const char *text, const char *needle) {
    size_t n = strlen(needle);
    if (!n) return 1;
    char first = (char)tolower((unsigned char)needle[0]);
    for (; *text; text++)
        if ((char)tolower((unsigned char)*text) == first && !_strnicmp(text, needle, n)) return 1;
    return 0;
}

static void path_of(uint32_t at, char *out, size_t room) {
    uint32_t chain[70];
    int n = 0;
    for (uint32_t i = at; i != ROOT && n < 70; i = live.entries[i].parent & ROOT) chain[n++] = i;
    size_t len = 0;
    while (n--) {
        const char *name = live.pool + live.entries[chain[n]].name;
        size_t m = strlen(name);
        if (len + m + 2 >= room) break;
        if (len) out[len++] = '\\';
        memcpy(out + len, name, m);
        len += m;
    }
    out[len] = 0;
}

static int scan(LONG stamp, const char *needle, size_t n, int pass, uint32_t *at, uint32_t *found, uint32_t most) {
    char path[4096];
    AcquireSRWLockShared(&index_lock);
    uint32_t i = *at, stop = i + 8192 < live.count ? i + 8192 : live.count;
    for (; i < stop && *found < most && stamp == wanted; i++) {
        if ((live.entries[i].parent & ROOT) == ROOT) continue;
        const char *name = live.pool + live.entries[i].name;
        int head = !_strnicmp(name, needle, n);
        if (pass == 0 ? !head : pass == 1 ? head || !has(name, needle) : !head && !has(name, needle)) continue;
        path_of(i, path, sizeof path);
        give(stamp, live.entries[i].parent & FOLDER ? 1 : 2, strrchr(path, '\\') + 1, path);
        (*found)++;
    }
    *at = i;
    int more = i < live.count;
    ReleaseSRWLockShared(&index_lock);
    return more;
}

static void find_names(LONG stamp, const char *needle, uint32_t most) {
    index_wanted();
    uint32_t found = 0, at = 0;
    size_t n = strlen(needle);
    if (!n) return;
    for (int wait = 0; wait < 20 && !indexed && stamp == wanted; wait++) Sleep(10);
    if (!indexed) {
        while (stamp == wanted && found < most) {
            if (scan(stamp, needle, n, 2, &at, &found, most)) continue;
            if (indexed) break;
            Sleep(30);
        }
        return;
    }
    for (int pass = 0; pass < 2; pass++)
        for (at = 0; stamp == wanted && found < most && scan(stamp, needle, n, pass, &at, &found, most);) {}
}

static int holds(const wchar_t *file, const char *needle, char *line, size_t room) {
    if (!*needle) return 0;
    HANDLE h = CreateFileW(file, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                           OPEN_EXISTING, FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    if (h == INVALID_HANDLE_VALUE) return 0;
    static const DWORD step = 1 << 20;
    size_t n = strlen(needle);
    unsigned char fold[256];
    for (int i = 0; i < 256; i++) fold[i] = (unsigned char)tolower(i);
    unsigned char head = fold[(unsigned char)needle[0]], tail = fold[(unsigned char)needle[n - 1]];
    char *buf = malloc(step + n + 1);
    size_t carry = 0;
    int first = 1, found = 0;
    DWORD got = 0;
    while (buf && !found && ReadFile(h, buf + carry, step, &got, NULL) && got) {
        size_t all = carry + got;
        if (first && memchr(buf, 0, all < 4096 ? all : 4096)) break;
        first = 0;
        buf[all] = 0;
        size_t count = all < n ? 0 : all - n + 1;
        for (size_t i = 0; i < count; i++)
            if (fold[(unsigned char)buf[i + n - 1]] == tail && fold[(unsigned char)buf[i]] == head &&
                !_strnicmp(buf + i, needle, n)) {
                size_t a = i, b = i + n;
                while (a && i - a < 30 && buf[a - 1] != '\n') a--;
                while (b < all && b - i < 70 && buf[b] != '\n' && buf[b] != '\r') b++;
                while ((buf[a] & 0xC0) == 0x80 && a < i) a++;
                while (b < all && (buf[b] & 0xC0) == 0x80) b++;
                size_t m = b - a < room - 1 ? b - a : room - 1;
                memcpy(line, buf + a, m);
                line[m] = 0;
                for (char *p = line; *p; p++) if (*p == '\t' || *p == '\r' || *p == '\n') *p = ' ';
                found = 1;
                break;
            }
        carry = all < n - 1 ? all : n - 1;
        memmove(buf, buf + all - carry, carry);
    }
    free(buf);
    CloseHandle(h);
    return found;
}

static void inside(LONG stamp, wchar_t *dir, size_t len, const char *needle, int depth) {
    if (depth > 40 || len + 4 >= 2048) return;
    wcscpy(dir + len, L"\\*");
    WIN32_FIND_DATAW d;
    HANDLE h = FindFirstFileExW(dir, FindExInfoBasic, &d, FindExSearchNameMatch, NULL, FIND_FIRST_EX_LARGE_FETCH);
    dir[len] = 0;
    if (h == INVALID_HANDLE_VALUE) return;
    do {
        if (stamp != wanted || row_count >= ROWS) break;
        if (!wcscmp(d.cFileName, L".") || !wcscmp(d.cFileName, L"..") || left_out(d.cFileName)) continue;
        size_t n = wcslen(d.cFileName);
        if (len + n + 4 >= 2048 || d.dwFileAttributes & (FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_OFFLINE)) continue;
        dir[len] = L'\\';
        wcscpy(dir + len + 1, d.cFileName);
        if (d.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) inside(stamp, dir, len + 1 + n, needle, depth + 1);
        else if (!d.nFileSizeHigh && d.nFileSizeLow <= (64u << 20)) {
            char line[240], path[4096], label[1300];
            if (holds(dir, needle, line, sizeof line)) {
                utf8(dir, path, sizeof path);
                const char *base = strrchr(path, '\\');
                _snprintf(label, sizeof label - 1, "%s   %s", base ? base + 1 : path, line);
                label[sizeof label - 1] = 0;
                give(stamp, 2, label, path);
            }
        }
        dir[len] = 0;
    } while (FindNextFileW(h, &d));
    FindClose(h);
}

static void apps_in(LONG stamp, const wchar_t *dir, const char *needle, int depth) {
    wchar_t path[1024];
    _snwprintf(path, 1023, L"%ls\\*", dir);
    path[1023] = 0;
    WIN32_FIND_DATAW d;
    HANDLE h = FindFirstFileW(path, &d);
    if (h == INVALID_HANDLE_VALUE) return;
    do {
        if (d.cFileName[0] == L'.') continue;
        _snwprintf(path, 1023, L"%ls\\%ls", dir, d.cFileName);
        if (d.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) { if (depth < 6) apps_in(stamp, path, needle, depth + 1); continue; }
        wchar_t *dot = wcsrchr(d.cFileName, L'.');
        if (!dot || _wcsicmp(dot, L".lnk")) continue;
        *dot = 0;
        char name[520], full[3072];
        utf8(d.cFileName, name, sizeof name);
        if (!has(name, needle)) continue;
        utf8(path, full, sizeof full);
        give(stamp, 3, name, full);
    } while (row_count < 40 && FindNextFileW(h, &d));
    FindClose(h);
}

static const char *json_value(const char *at, char *out, size_t room) {
    const char *p = strchr(at, ':');
    out[0] = 0;
    if (!p) return at + 1;
    p = strchr(p, '"');
    if (!p) return at + 1;
    size_t n = 0;
    for (p++; *p && *p != '"'; p++) {
        if (*p == '\\' && p[1]) p++;
        if (n + 1 < room) out[n++] = *p;
    }
    out[n] = 0;
    return p;
}

static void bookmarks(LONG stamp, int folder, const wchar_t *under, const char *needle) {
    wchar_t root[MAX_PATH], path[1024];
    if (FAILED(SHGetFolderPathW(NULL, folder, NULL, 0, root))) return;
    _snwprintf(path, 1023, L"%ls\\%ls", root, under);
    path[1023] = 0;
    HANDLE h = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, 0, NULL);
    if (h == INVALID_HANDLE_VALUE) return;
    DWORD size = GetFileSize(h, NULL), got = 0;
    char *text = size && size < (32u << 20) ? malloc(size + 1) : NULL;
    if (text && ReadFile(h, text, size, &got, NULL)) {
        text[got] = 0;
        char name[400] = "", url[1200];
        uint32_t found = 0;
        for (const char *p = text; (p = strchr(p, '"')) && found < 30; p++) {
            if (!strncmp(p, "\"name\"", 6)) p = json_value(p + 6, name, sizeof name);
            else if (!strncmp(p, "\"url\"", 5)) {
                p = json_value(p + 5, url, sizeof url);
                if (!strncmp(url, "http", 4) && (has(name, needle) || has(url, needle))) { give(stamp, 4, name[0] ? name : url, url); found++; }
            }
        }
    }
    free(text);
    CloseHandle(h);
}

static const char *const settings_pages[][2] = {
    { "Display", "ms-settings:display" }, { "Sound", "ms-settings:sound" }, { "Notifications", "ms-settings:notifications" },
    { "Power and battery", "ms-settings:powersleep" }, { "Storage", "ms-settings:storagesense" }, { "Bluetooth and devices", "ms-settings:bluetooth" },
    { "Printers and scanners", "ms-settings:printers" }, { "Mouse", "ms-settings:mousetouchpad" }, { "Network and internet", "ms-settings:network" },
    { "Wi-Fi", "ms-settings:network-wifi" }, { "VPN", "ms-settings:network-vpn" }, { "Personalization", "ms-settings:personalization" },
    { "Background", "ms-settings:personalization-background" }, { "Colors", "ms-settings:colors" }, { "Themes", "ms-settings:themes" },
    { "Taskbar", "ms-settings:taskbar" }, { "Installed apps", "ms-settings:appsfeatures" }, { "Default apps", "ms-settings:defaultapps" },
    { "Startup apps", "ms-settings:startupapps" }, { "Accounts", "ms-settings:yourinfo" }, { "Date and time", "ms-settings:dateandtime" },
    { "Language and region", "ms-settings:regionlanguage" }, { "Gaming", "ms-settings:gaming-gamebar" }, { "Accessibility", "ms-settings:easeofaccess" },
    { "Privacy and security", "ms-settings:privacy" }, { "Windows Update", "ms-settings:windowsupdate" }, { "About this PC", "ms-settings:about" },
    { "Nearby sharing", "ms-settings:crossdevice" }, { "Clipboard", "ms-settings:clipboard" }, { "Multitasking", "ms-settings:multitasking" },
};

typedef struct { LONG stamp; uint32_t mode; char needle[512]; wchar_t dir[2048]; } Ask;

static DWORD WINAPI search(void *arg) {
    Ask *a = arg;
    if (a->mode == 1) find_names(a->stamp, a->needle, ROWS);
    else if (a->mode == 2) {
        if (a->dir[0] && a->needle[0]) {
            size_t n = wcslen(a->dir);
            while (n && a->dir[n - 1] == L'\\') a->dir[--n] = 0;
            inside(a->stamp, a->dir, n, a->needle, 0);
        }
    } else if (a->needle[0]) {
        wchar_t start[MAX_PATH];
        if (SUCCEEDED(SHGetFolderPathW(NULL, CSIDL_PROGRAMS, NULL, 0, start))) apps_in(a->stamp, start, a->needle, 0);
        if (SUCCEEDED(SHGetFolderPathW(NULL, CSIDL_COMMON_PROGRAMS, NULL, 0, start))) apps_in(a->stamp, start, a->needle, 0);
        for (size_t i = 0; i < sizeof settings_pages / sizeof *settings_pages; i++)
            if (has(settings_pages[i][0], a->needle)) give(a->stamp, 5, settings_pages[i][0], settings_pages[i][1]);
        bookmarks(a->stamp, CSIDL_LOCAL_APPDATA, L"Google\\Chrome\\User Data\\Default\\Bookmarks", a->needle);
        bookmarks(a->stamp, CSIDL_LOCAL_APPDATA, L"Microsoft\\Edge\\User Data\\Default\\Bookmarks", a->needle);
        find_names(a->stamp, a->needle, 40);
    }
    if (a->stamp == wanted) running = 0;
    free(a);
    return 0;
}

void blood_bf_find_start(uint32_t mode, const uint8_t *needle, size_t len, const uint8_t *dir, size_t dlen) {
    AcquireSRWLockExclusive(&lock);
    LONG stamp = InterlockedIncrement(&wanted);
    clear_rows();
    running = 0;
    ReleaseSRWLockExclusive(&lock);
    if (!len || len >= 500) return;
    Ask *a = calloc(1, sizeof *a);
    if (!a) return;
    a->stamp = stamp;
    a->mode = mode;
    memcpy(a->needle, needle, len);
    if (dlen) MultiByteToWideChar(CP_UTF8, 0, (const char *)dir, (int)dlen, a->dir, 2047);
    running = 1;
    HANDLE t = CreateThread(NULL, 0, search, a, 0, NULL);
    if (t) CloseHandle(t); else { free(a); running = 0; }
}
uint32_t blood_bf_find_running(void) { return (uint32_t)running; }
uint32_t blood_bf_find_indexing(void) { return (uint32_t)(indexing && !indexed); }
uint32_t blood_bf_find_count(void) { return row_count; }
uint32_t blood_bf_find_kind(uint32_t i) { return i < row_count ? rows[i].kind : 0; }
uint32_t blood_bf_find_len(uint32_t i, uint32_t which) { return i < row_count ? (uint32_t)strlen(which ? rows[i].target : rows[i].label) : 0; }
uint32_t blood_bf_find_byte(uint32_t i, uint32_t which, uint32_t k) {
    return k < blood_bf_find_len(i, which) ? (uint8_t)(which ? rows[i].target : rows[i].label)[k] : 0;
}

typedef struct { HANDLE process; DWORD pid; POINT at; HWND found; } Placing;

static BOOL CALLBACK window_of(HWND h, LPARAM data) {
    Placing *p = (Placing *)data;
    DWORD pid = 0;
    GetWindowThreadProcessId(h, &pid);
    if (pid != p->pid || !IsWindowVisible(h) || GetWindow(h, GW_OWNER)) return TRUE;
    p->found = h;
    return FALSE;
}

static DWORD WINAPI place(void *arg) {
    Placing *p = arg;
    p->found = NULL;
    for (int i = 0; i < 300 && !p->found && WaitForSingleObject(p->process, 10) == WAIT_TIMEOUT; i++)
        EnumWindows(window_of, (LPARAM)p);
    RECT r;
    MONITORINFO m = { sizeof m };
    if (p->found && GetWindowRect(p->found, &r) && GetMonitorInfoW(MonitorFromPoint(p->at, MONITOR_DEFAULTTONEAREST), &m)) {
        int w = r.right - r.left, h = r.bottom - r.top;
        int x = p->at.x - 140, y = p->at.y - 20;
        if (x + w > m.rcWork.right) x = m.rcWork.right - w;
        if (y + h > m.rcWork.bottom) y = m.rcWork.bottom - h;
        if (x < m.rcWork.left) x = m.rcWork.left;
        if (y < m.rcWork.top) y = m.rcWork.top;
        SetWindowPos(p->found, NULL, x, y, 0, 0, SWP_NOSIZE | SWP_NOZORDER);
    }
    CloseHandle(p->process);
    free(p);
    return 0;
}

void blood_bf_new_window(const uint8_t *dir, size_t len) {
    wchar_t exe[1024], line[4096], wide[2048];
    int n = MultiByteToWideChar(CP_UTF8, 0, (const char *)dir, (int)len, wide, 2040);
    wide[n > 0 ? n : 0] = 0;
    if (!GetModuleFileNameW(NULL, exe, 1024)) return;
    size_t m = wcslen(wide);
    _snwprintf(line, 4095, L"\"%ls\" \"%ls%ls\"", exe, wide, m && wide[m - 1] == L'\\' ? L"." : L"");
    line[4095] = 0;
    STARTUPINFOW si = { sizeof si };
    PROCESS_INFORMATION pi = { 0 };
    POINT at;
    GetCursorPos(&at);
    if (CreateProcessW(exe, line, NULL, NULL, FALSE, 0, NULL, NULL, &si, &pi)) {
        CloseHandle(pi.hThread);
        Placing *p = malloc(sizeof *p);
        HANDLE t = NULL;
        if (p) { p->process = pi.hProcess; p->pid = pi.dwProcessId; p->at = at; t = CreateThread(NULL, 0, place, p, 0, NULL); }
        if (t) CloseHandle(t); else { CloseHandle(pi.hProcess); free(p); }
    }
}
uint32_t blood_bf_keys(void) {
    return (GetKeyState(VK_CONTROL) < 0 ? 1u : 0u) | (GetKeyState(VK_SHIFT) < 0 ? 2u : 0u);
}

uint32_t blood_bf_tab_drag(void) {
    void *blood_bf_window(void);
    HWND h = (HWND)blood_bf_window();
    POINT p;
    RECT r;
    if (!h || !GetCursorPos(&p) || !ScreenToClient(h, &p) || !GetClientRect(h, &r)) return 1;
    UINT dpi = GetDpiForWindow(h);
    int strip = MulDiv(64, (int)(dpi ? dpi : 96), 96);
    int away = p.y > strip || p.y < -strip / 3 || p.x < 0 || p.x > r.right;
    int down = GetAsyncKeyState(GetSystemMetrics(SM_SWAPBUTTON) ? VK_RBUTTON : VK_LBUTTON) < 0;
    return (down ? 1u : 0u) | (away ? 2u : 0u);
}
