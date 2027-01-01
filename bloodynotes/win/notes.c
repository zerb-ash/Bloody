#define COBJMACROS
#include <windows.h>
#include <commdlg.h>
#include <commctrl.h>
#include <shellapi.h>
#include <objbase.h>
#include <spellcheck.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

#define NONE UINT64_MAX
#define DOCS 128
#define BLOCK (64u * 1024u)
#define ADD_BLOCK 2048u
#define ADD_RESERVE (32ull << 30)
#define HEAP_LIMIT (64u * 1024u * 1024u)

typedef struct {
    int used, mapped, encoding, crlf;
    uint8_t *orig;
    uint8_t *view;
    uint64_t len;
    uint8_t *add;
    uint64_t add_len, add_cap;
    uint64_t *add_before;
    uint64_t add_blocks, add_room;
    HANDLE file, mapping, thread;
    volatile LONG stop, ready;
    uint64_t *before;
    volatile LONG64 longest, added_longest;
    uint64_t tail, scanned;
    wchar_t *source_path;
    wchar_t *old;
    uint64_t disk_size;
    FILETIME disk_time;
    struct SaveJob *job;
    HANDLE flusher;
    int printing;
} Doc;

static Doc docs[DOCS];

static Doc *get(uint32_t h) { return h >= 1 && h <= DOCS && docs[h - 1].used ? &docs[h - 1] : NULL; }

static wchar_t *wide(const uint8_t *s, size_t len) {
    int n = len ? MultiByteToWideChar(CP_UTF8, 0, (const char *)s, (int)len, NULL, 0) : 0;
    wchar_t *w = calloc((size_t)n + 1, sizeof *w);
    if (w && n) MultiByteToWideChar(CP_UTF8, 0, (const char *)s, (int)len, w, n);
    return w;
}

static uint8_t stage[1u << 17];
static uint32_t stage_len;

uint32_t blood_bn_at(uint32_t i) { return i < stage_len ? stage[i] : 0; }

static uint32_t stage_wide(const wchar_t *w) {
    int n = WideCharToMultiByte(CP_UTF8, 0, w, -1, (char *)stage, sizeof stage, NULL, NULL);
    stage_len = n > 0 ? (uint32_t)n - 1 : 0;
    return stage_len;
}

static const uint8_t *source(Doc *d, uint32_t src, uint64_t start, uint64_t *len) {
    uint64_t all = src ? d->add_len : d->len;
    if (start > all) start = all;
    if (*len > all - start) *len = all - start;
    return (src ? d->add : d->orig) + start;
}

uint32_t blood_bn_load(uint32_t h, uint32_t src, uint64_t start, uint64_t len) {
    Doc *d = get(h);
    stage_len = 0;
    if (!d) return 0;
    if (len > sizeof stage) len = sizeof stage;
    const uint8_t *p = source(d, src, start, &len);
    memcpy(stage, p, (size_t)len);
    return stage_len = (uint32_t)len;
}

static uint64_t count_bytes(const uint8_t *p, uint64_t n) {
    uint64_t c = 0;
    const uint8_t *end = p + n;
    while (p < end) {
        const uint8_t *q = memchr(p, '\n', (size_t)(end - p));
        if (!q) break;
        c++;
        p = q + 1;
    }
    return c;
}

static uint64_t line_cols(const uint8_t *p, uint64_t n) {
    uint64_t c = 0;
    if (n > 65536) return n;
    for (uint64_t i = 0; i < n; i++) c += p[i] == '\t' ? 4 : p[i] >= 32 && (p[i] & 0xC0) != 0x80;
    return c;
}

static void measure(const uint8_t *base, uint64_t *from, uint64_t at, uint64_t to, volatile LONG64 *best) {
    while (at < to) {
        const uint8_t *q = memchr(base + at, '\n', (size_t)(to - at));
        uint64_t end = q ? (uint64_t)(q - base) : to;
        if (end - *from > (uint64_t)*best) {
            uint64_t cols = line_cols(base + *from, end - *from);
            if (cols > (uint64_t)*best) InterlockedExchange64(best, (LONG64)cols);
        }
        if (!q) break;
        *from = at = end + 1;
    }
}

static DWORD WINAPI index_lines(void *arg) {
    Doc *d = arg;
    uint64_t blocks = d->len / BLOCK + 1, total = 0, line = 0;
    for (uint64_t b = 0; b < blocks && !d->stop; b++) {
        d->before[b] = total;
        uint64_t at = b * BLOCK, n = d->len - at < BLOCK ? d->len - at : BLOCK;
        total += count_bytes(d->orig + at, n);
        measure(d->orig, &line, at, at + n, &d->longest);
    }
    d->before[blocks] = total;
    if (!d->stop) InterlockedExchange(&d->ready, 1);
    return 0;
}

static uint64_t orig_before(Doc *d, uint64_t at) {
    uint64_t b = at / BLOCK;
    return d->before[b] + count_bytes(d->orig + b * BLOCK, at - b * BLOCK);
}

static uint64_t added_before(Doc *d, uint64_t at) {
    uint64_t b = at / ADD_BLOCK < d->add_blocks ? at / ADD_BLOCK : d->add_blocks;
    uint64_t have = d->add_before ? d->add_before[b] : 0;
    return have + count_bytes(d->add + b * ADD_BLOCK, at - b * ADD_BLOCK);
}

// Counts of added pieces already worked out. A document built by pasting holds the same piece
// thousands of times, and the added text never changes.
static struct { uint32_t h; uint64_t start, len, count; } counted[256];
static void forget_counts(void) { memset(counted, 0, sizeof counted); }

uint64_t blood_bn_count_nl(uint32_t h, uint32_t src, uint64_t start, uint64_t len) {
    Doc *d = get(h);
    if (!d) return 0;
    const uint8_t *p = source(d, src, start, &len);
    if (src) {
        uint32_t slot = (uint32_t)((start * 31 + len) % 256);
        if (counted[slot].h == h && counted[slot].start == start && counted[slot].len == len && len) return counted[slot].count;
        uint64_t n = len <= 2u * ADD_BLOCK ? count_bytes(p, len) : added_before(d, start + len) - added_before(d, start);
        counted[slot].h = h;
        counted[slot].start = start;
        counted[slot].len = len;
        counted[slot].count = n;
        return n;
    }
    if (len <= 4u * 1024u * 1024u) return count_bytes(p, len);
    if (!d->ready) return NONE;
    return orig_before(d, start + len) - orig_before(d, start);
}

uint64_t blood_bn_nth_nl(uint32_t h, uint32_t src, uint64_t start, uint64_t len, uint64_t n) {
    Doc *d = get(h);
    if (!d) return NONE;
    const uint8_t *p = source(d, src, start, &len), *q = p, *end = p + len;
    if (src && d->add_blocks && len > 2u * ADD_BLOCK) {
        uint64_t want = added_before(d, start) + n;
        uint64_t lo = start / ADD_BLOCK, hi = (start + len) / ADD_BLOCK;
        if (hi > d->add_blocks) hi = d->add_blocks;
        while (lo < hi) {
            uint64_t mid = (lo + hi + 1) / 2;
            if (d->add_before[mid] <= want) lo = mid; else hi = mid - 1;
        }
        if (lo * ADD_BLOCK > start) {
            q = d->add + lo * ADD_BLOCK;
            n = want - d->add_before[lo];
        }
    }
    if (!src && d->ready && len > BLOCK) {
        uint64_t want = orig_before(d, start) + n;
        uint64_t lo = start / BLOCK, hi = (start + len) / BLOCK;
        while (lo < hi) {
            uint64_t mid = (lo + hi + 1) / 2;
            if (d->before[mid] <= want) lo = mid; else hi = mid - 1;
        }
        if (lo * BLOCK > start) {
            q = d->orig + lo * BLOCK;
            n = want - d->before[lo];
        }
    }
    while (q < end) {
        const uint8_t *r = memchr(q, '\n', (size_t)(end - q));
        if (!r) break;
        if (!n) return (uint64_t)(r - p);
        n--;
        q = r + 1;
    }
    return NONE;
}

uint64_t blood_bn_first_nl(uint32_t h, uint32_t src, uint64_t start, uint64_t len) {
    Doc *d = get(h);
    if (!d) return NONE;
    const uint8_t *p = source(d, src, start, &len), *q = memchr(p, '\n', (size_t)len);
    return q ? (uint64_t)(q - p) : NONE;
}

uint64_t blood_bn_last_nl(uint32_t h, uint32_t src, uint64_t start, uint64_t len) {
    Doc *d = get(h);
    if (!d) return NONE;
    const uint8_t *p = source(d, src, start, &len);
    while (len) if (p[--len] == '\n') return len;
    return NONE;
}

uint64_t blood_bn_longest(uint32_t h) {
    Doc *d = get(h);
    if (!d) return 0;
    LONG64 a = d->longest, b = d->added_longest;
    return (uint64_t)(a > b ? a : b);
}
uint32_t blood_bn_ready(uint32_t h) { Doc *d = get(h); return !d || d->ready ? 1 : 0; }

static void wait_flush(Doc *d) {
    if (!d->flusher) return;
    WaitForSingleObject(d->flusher, INFINITE);
    CloseHandle(d->flusher);
    d->flusher = NULL;
}

static void stop_index(Doc *d) {
    if (d->thread) {
        InterlockedExchange(&d->stop, 1);
        WaitForSingleObject(d->thread, INFINITE);
        CloseHandle(d->thread);
        d->thread = NULL;
    }
    d->stop = d->ready = 0;
}

static void release(Doc *d) {
    stop_index(d);
    if (d->mapped) {
        if (d->view) UnmapViewOfFile(d->view);
        if (d->mapping) CloseHandle(d->mapping);
        if (d->file) CloseHandle(d->file);
    } else free(d->view);
    free(d->before);
    d->view = d->orig = NULL;
    d->before = NULL;
    d->mapping = d->file = NULL;
    d->mapped = 0;
    d->len = 0;
    d->stop = d->ready = 0;
}

static void finish_job(Doc *d);
static void pasted_gone(uint32_t h);

void blood_bn_close(uint32_t h) {
    Doc *d = get(h);
    if (!d) return;
    if (d->job) finish_job(d);
    release(d);
    wait_flush(d);
    if (d->old) { DeleteFileW(d->old); free(d->old); }
    free(d->source_path);
    if (d->add) VirtualFree(d->add, 0, MEM_RELEASE);
    free(d->add_before);
    memset(d, 0, sizeof *d);
    forget_counts();
    pasted_gone(h);
}

static int valid_utf8(const uint8_t *p, uint64_t n) {
    uint64_t i = 0;
    while (i < n) {
        uint8_t c = p[i];
        int extra = c < 0x80 ? 0 : (c & 0xE0) == 0xC0 && c >= 0xC2 ? 1 : (c & 0xF0) == 0xE0 ? 2 : (c & 0xF8) == 0xF0 && c <= 0xF4 ? 3 : -1;
        if (extra < 0) return 0;
        if (i + extra >= n) return 1;
        for (int k = 1; k <= extra; k++) if ((p[i + k] & 0xC0) != 0x80) return 0;
        i += extra + 1;
    }
    return 1;
}

static void stamp(Doc *d, const wchar_t *path) {
    WIN32_FILE_ATTRIBUTE_DATA a;
    if (!GetFileAttributesExW(path, GetFileExInfoStandard, &a)) { d->disk_size = NONE; return; }
    d->disk_size = ((uint64_t)a.nFileSizeHigh << 32) | a.nFileSizeLow;
    d->disk_time = a.ftLastWriteTime;
}

static int put(HANDLE f, const void *p, uint64_t n) {
    const uint8_t *s = p;
    while (n) {
        DWORD step = n > (1u << 26) ? (1u << 26) : (DWORD)n, wrote = 0;
        if (!WriteFile(f, s, step, &wrote, NULL) || !wrote) return 0;
        s += wrote;
        n -= wrote;
    }
    return 1;
}

// A save writes its new bytes and where they go to `<file>.bnsave` first, so a crash or a power
// cut in the middle of an in-place write is finished the next time the file is opened.
#define JOURNAL 0x314A4E42u
#define JOURNAL_END 0x454E4F44u

static wchar_t *beside(const wchar_t *path, const wchar_t *suffix) {
    size_t n = wcslen(path) + wcslen(suffix) + 1;
    wchar_t *w = malloc(n * 2);
    if (w) swprintf(w, n, L"%ls%ls", path, suffix);
    return w;
}

static int take(HANDLE f, void *p, uint64_t n) {
    uint8_t *s = p;
    while (n) {
        DWORD step = n > (1u << 26) ? (1u << 26) : (DWORD)n, got = 0;
        if (!ReadFile(f, s, step, &got, NULL) || !got) return 0;
        s += got;
        n -= got;
    }
    return 1;
}

static int apply_journal(const wchar_t *path) {
    wchar_t *name = beside(path, L".bnsave");
    if (!name) return 0;
    HANDLE j = CreateFileW(name, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL);
    if (j == INVALID_HANDLE_VALUE) { free(name); return 1; }
    uint32_t magic = 0, end = 0, count = 0;
    uint64_t length = 0;
    LARGE_INTEGER tail = { .QuadPart = -4 }, zero = { 0 };
    int complete = take(j, &magic, 4) && magic == JOURNAL && take(j, &length, 8) && take(j, &count, 4) &&
        SetFilePointerEx(j, tail, NULL, FILE_END) && take(j, &end, 4) && end == JOURNAL_END;
    int ok = 1;
    if (complete) {
        SetFilePointerEx(j, zero, NULL, FILE_BEGIN);
        take(j, &magic, 4); take(j, &length, 8); take(j, &count, 4);
        HANDLE f = CreateFileW(path, GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, 0, NULL);
        ok = f != INVALID_HANDLE_VALUE;
        uint8_t *buf = malloc(1u << 22);
        for (uint32_t i = 0; ok && buf && i < count; i++) {
            uint64_t off = 0, n = 0;
            ok = take(j, &off, 8) && take(j, &n, 8);
            LARGE_INTEGER at = { .QuadPart = (LONGLONG)off };
            ok = ok && SetFilePointerEx(f, at, NULL, FILE_BEGIN);
            while (ok && n) {
                uint64_t step = n < (1u << 22) ? n : (1u << 22);
                ok = take(j, buf, step) && put(f, buf, step);
                n -= step;
            }
        }
        free(buf);
        if (ok) {
            LARGE_INTEGER size;
            ok = GetFileSizeEx(f, &size) != 0;
            if (ok && (uint64_t)size.QuadPart != length) {
                LARGE_INTEGER at = { .QuadPart = (LONGLONG)length };
                ok = SetFilePointerEx(f, at, NULL, FILE_BEGIN) && SetEndOfFile(f);
            }
            ok = ok && FlushFileBuffers(f);
        }
        if (f != INVALID_HANDLE_VALUE) CloseHandle(f);
    }
    CloseHandle(j);
    if (ok) DeleteFileW(name);
    free(name);
    return ok;
}

static void start_index(Doc *d) {
    free(d->before);
    d->stop = d->ready = 0;
    d->longest = 0;
    d->before = calloc((size_t)(d->len / BLOCK) + 2, sizeof *d->before);
    if (!d->before) return;
    if (d->len <= 4u * 1024u * 1024u) index_lines(d);
    else d->thread = CreateThread(NULL, 0, index_lines, d, 0, NULL);
}

static int map_original(Doc *d, const wchar_t *path) {
    HANDLE f = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_RANDOM_ACCESS, NULL);
    if (f == INVALID_HANDLE_VALUE) return 0;
    LARGE_INTEGER size;
    if (!GetFileSizeEx(f, &size)) { CloseHandle(f); return 0; }
    uint64_t n = (uint64_t)size.QuadPart;
    uint8_t *bytes = NULL;
    if (n > HEAP_LIMIT) {
        d->mapping = CreateFileMappingW(f, NULL, PAGE_READONLY, 0, 0, NULL);
        bytes = d->mapping ? MapViewOfFile(d->mapping, FILE_MAP_READ, 0, 0, 0) : NULL;
        if (!bytes) { if (d->mapping) CloseHandle(d->mapping); d->mapping = NULL; CloseHandle(f); return 0; }
        d->mapped = 1;
        d->file = f;
    } else {
        bytes = malloc((size_t)n + 1);
        uint64_t got = 0;
        while (bytes && got < n) {
            DWORD step = 0;
            if (!ReadFile(f, bytes + got, (DWORD)(n - got), &step, NULL) || !step) break;
            got += step;
        }
        CloseHandle(f);
        if (!bytes) return 0;
        n = got;
        d->mapped = 0;
    }
    d->view = d->orig = bytes;
    d->len = n;
    if (n >= 3 && bytes[0] == 0xEF && bytes[1] == 0xBB && bytes[2] == 0xBF) {
        d->orig += 3;
        d->len -= 3;
    }
    return 1;
}

static int convert(Doc *d, const wchar_t *temp) {
    HANDLE f = CreateFileW(temp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_TEMPORARY, NULL);
    if (f == INVALID_HANDLE_VALUE) return 0;
    const uint32_t step = 1u << 22;
    wchar_t *w = malloc((size_t)step * 2 + 4);
    char *out = malloc((size_t)step * 3 + 8);
    int ok = w && out;
    const uint8_t *p = d->orig + (d->encoding == 4 ? 0 : 2);
    uint64_t left = d->len - (d->encoding == 4 ? 0 : 2);
    while (ok && left) {
        uint64_t n = left < step ? left : step;
        int units;
        if (d->encoding == 4) {
            if (n < left) while (n > 1 && p[n - 1] != '\n' && n > step - 4096) n--;
            units = MultiByteToWideChar(CP_ACP, 0, (const char *)p, (int)n, w, step);
        } else {
            n &= ~(uint64_t)1;
            if (!n) break;
            units = (int)(n / 2);
            memcpy(w, p, (size_t)n);
            if (d->encoding == 3) for (int i = 0; i < units; i++) w[i] = (wchar_t)((w[i] >> 8) | (w[i] << 8));
            if (n < left && units > 1 && IS_HIGH_SURROGATE(w[units - 1])) { units--; n -= 2; }
        }
        int got = units ? WideCharToMultiByte(CP_UTF8, 0, w, units, out, step * 3 + 8, NULL, NULL) : 0;
        ok = (!units || got) && put(f, out, got);
        p += n;
        left -= n;
    }
    free(w);
    free(out);
    CloseHandle(f);
    return ok;
}

static int load_file(Doc *d, const wchar_t *path) {
    apply_journal(path);
    if (!map_original(d, path)) return 0;
    free(d->source_path);
    d->source_path = _wcsdup(path);
    stamp(d, path);
    const uint8_t *b = d->view;
    uint64_t size = d->len;
    d->encoding = d->orig != d->view ? 1 : 0;
    if (!d->encoding && size >= 2 && ((b[0] == 0xFF && b[1] == 0xFE) || (b[0] == 0xFE && b[1] == 0xFF))) d->encoding = b[0] == 0xFE ? 3 : 2;
    else if (!d->encoding && size) {
        uint64_t part = size < BLOCK ? size : BLOCK;
        if (!valid_utf8(d->orig, d->mapped ? part : size)) d->encoding = 4;
    }
    if (d->encoding >= 2) {
        wchar_t dir[MAX_PATH], temp[MAX_PATH];
        if (!GetTempPathW(MAX_PATH, dir) || !GetTempFileNameW(dir, L"bn", 0, temp)) return 0;
        int encoding = d->encoding;
        int ok = convert(d, temp);
        release(d);
        d->len = 0;
        ok = ok && map_original(d, temp);
        d->encoding = encoding;
        if (ok && d->mapped) { free(d->old); d->old = _wcsdup(temp); } else DeleteFileW(temp);
        if (!ok) return 0;
    }
    uint64_t look = d->len < BLOCK ? d->len : BLOCK;
    const uint8_t *nl = look ? memchr(d->orig, '\n', (size_t)look) : NULL;
    d->crlf = !nl || (nl > d->orig && nl[-1] == '\r');
    start_index(d);
    return 1;
}

static uint32_t new_slot(void) {
    for (uint32_t i = 0; i < DOCS; i++) if (!docs[i].used) {
        memset(&docs[i], 0, sizeof docs[i]);
        docs[i].used = 1;
        docs[i].crlf = 1;
        docs[i].ready = 1;
        return i + 1;
    }
    return 0;
}

uint32_t blood_bn_new(void) { return new_slot(); }

uint32_t blood_bn_open(const uint8_t *path, size_t len) {
    uint32_t h = new_slot();
    if (!h) return 0;
    Doc *d = get(h);
    d->ready = 0;
    wchar_t *w = wide(path, len);
    int ok = w && load_file(d, w);
    free(w);
    if (!ok) { blood_bn_close(h); return 0; }
    return h;
}

uint64_t blood_bn_len(uint32_t h) { Doc *d = get(h); return d ? d->len : 0; }
uint32_t blood_bn_encoding(uint32_t h) { Doc *d = get(h); return d ? d->encoding : 0; }
uint32_t blood_bn_crlf(uint32_t h) { Doc *d = get(h); return d ? d->crlf : 1; }
uint32_t blood_bn_mapped(uint32_t h) { Doc *d = get(h); return d ? d->mapped : 0; }

static int reserve(Doc *d, uint64_t more) {
    if (d->add_len + more <= d->add_cap) return 1;
    if (more > ADD_RESERVE - d->add_len) return 0;
    if (!d->add) d->add = VirtualAlloc(NULL, ADD_RESERVE, MEM_RESERVE, PAGE_NOACCESS);
    if (!d->add) return 0;
    uint64_t cap = (d->add_len + more + 0xFFFFFull) & ~0xFFFFFull;
    if (cap > ADD_RESERVE) cap = ADD_RESERVE;
    if (!VirtualAlloc(d->add + d->add_cap, (size_t)(cap - d->add_cap), MEM_COMMIT, PAGE_READWRITE)) return 0;
    d->add_cap = cap;
    return 1;
}

static uint64_t count_bytes(const uint8_t *p, uint64_t n);

static void index_added(Doc *d) {
    measure(d->add, &d->tail, d->scanned, d->add_len, &d->added_longest);
    d->scanned = d->add_len;
    while ((d->add_blocks + 1) * ADD_BLOCK <= d->add_len) {
        if (d->add_blocks + 2 > d->add_room) {
            uint64_t room = d->add_room ? d->add_room * 2 : 64;
            uint64_t *a = realloc(d->add_before, (size_t)room * sizeof *a);
            if (!a) return;
            if (!d->add_room) a[0] = 0;
            d->add_before = a;
            d->add_room = room;
        }
        uint64_t b = d->add_blocks++;
        d->add_before[b + 1] = d->add_before[b] + count_bytes(d->add + b * ADD_BLOCK, ADD_BLOCK);
    }
}

uint64_t blood_bn_append(uint32_t h, const uint8_t *s, size_t len) {
    Doc *d = get(h);
    if (!d || !reserve(d, len)) return NONE;
    memcpy(d->add + d->add_len, s, len);
    d->add_len += len;
    index_added(d);
    return d->add_len - len;
}
uint64_t blood_bn_add_len(uint32_t h) { Doc *d = get(h); return d ? d->add_len : 0; }

typedef struct { uint32_t src; uint64_t start, len; } Piece;
static Piece *pieces;
static uint32_t piece_count, piece_cap;

void blood_bn_pieces_clear(void) { piece_count = 0; }
void blood_bn_piece(uint32_t src, uint64_t start, uint64_t len) {
    if (piece_count == piece_cap) {
        uint32_t cap = piece_cap ? piece_cap * 2 : 256;
        Piece *p = realloc(pieces, cap * sizeof *p);
        if (!p) return;
        pieces = p;
        piece_cap = cap;
    }
    pieces[piece_count++] = (Piece){ src, start, len };
}

static uint64_t total(void) {
    uint64_t n = 0;
    for (uint32_t i = 0; i < piece_count; i++) n += pieces[i].len;
    return n;
}

static void copy_range(Doc *d, uint64_t from, uint64_t n, uint8_t *out) {
    uint64_t at = 0;
    for (uint32_t i = 0; i < piece_count && n; i++) {
        Piece p = pieces[i];
        if (from < at + p.len) {
            uint64_t off = from - at, take = p.len - off < n ? p.len - off : n;
            memcpy(out, (p.src ? d->add : d->orig) + p.start + off, (size_t)take);
            out += take;
            from += take;
            n -= take;
        }
        at += p.len;
    }
}

static void fold(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ) {
        uint8_t c = p[i];
        if (c < 0x80) { if (c >= 'A' && c <= 'Z') p[i] = c + 32; i++; }
        else if ((c & 0xE0) == 0xC0 && i + 1 < n) {
            wchar_t u = (wchar_t)(((c & 0x1F) << 6) | (p[i + 1] & 0x3F)), l = (wchar_t)(uintptr_t)CharLowerW((LPWSTR)(uintptr_t)u);
            if (l >= 0x80 && l < 0x800) { p[i] = 0xC0 | (l >> 6); p[i + 1] = 0x80 | (l & 0x3F); }
            i += 2;
        } else if ((c & 0xF0) == 0xE0 && i + 2 < n) {
            wchar_t u = (wchar_t)(((c & 0x0F) << 12) | ((p[i + 1] & 0x3F) << 6) | (p[i + 2] & 0x3F)), l = (wchar_t)(uintptr_t)CharLowerW((LPWSTR)(uintptr_t)u);
            if (l >= 0x800) { p[i] = 0xE0 | (l >> 12); p[i + 1] = 0x80 | ((l >> 6) & 0x3F); p[i + 2] = 0x80 | (l & 0x3F); }
            i += 3;
        } else i++;
    }
}

#define CHUNK (1u << 20)

#define F_CASE 1
#define F_WORD 2
#define F_REGEX 4
#define REACH 4096
#define ITEMS 256

// One step of a pattern: a set of bytes and how often it repeats. kind 1 is ^, 2 is $, 3 is a word
// edge (\b), 4 starts the next alternative (|). `wide` sets take a whole UTF-8 character.
typedef struct { uint8_t set[32], kind, wide; int min, max; } Item;
static struct {
    uint8_t text[4096];
    size_t n;
    uint32_t flags;
    Item items[ITEMS];
    int count, ok;
    uint64_t first[4];
} pat;
static uint64_t found_len;
uint64_t blood_bn_found_len(void) { return found_len; }

static void put_byte(uint8_t *set, int c) { set[c >> 3] |= (uint8_t)(1 << (c & 7)); }
static int has_byte(const uint8_t *set, int c) { return set[c >> 3] >> (c & 7) & 1; }
static int word_byte(uint8_t c) { return c >= 0x80 || c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }

static void both_cases(uint8_t *set) {
    for (int c = 'a'; c <= 'z'; c++) {
        if (has_byte(set, c)) put_byte(set, c - 32);
        if (has_byte(set, c - 32)) put_byte(set, c);
    }
}

static int class_of(uint8_t c, uint8_t *set, uint8_t *wide) {
    int lower = c | 32;
    if (lower != 'd' && lower != 'w' && lower != 's') return 0;
    for (int b = 0; b < 256; b++) {
        int in = lower == 'd' ? b >= '0' && b <= '9' : lower == 'w' ? word_byte((uint8_t)b) : b == ' ' || b == '\t';
        if (c != lower) in = !in && b != '\n' && b != '\r' && (b < 0x80 || b >= 0xC0);
        if (in) put_byte(set, b);
    }
    if (c != lower) *wide = 1;
    return 1;
}
static uint8_t escaped(uint8_t c) { return c == 't' ? '\t' : c == 'r' ? '\r' : c == 'n' ? '\n' : c; }

static int compile(const uint8_t *p, size_t n, int fold_case) {
    pat.count = 0;
    size_t i = 0;
    while (i < n) {
        if (pat.count >= ITEMS) return 0;
        Item *it = &pat.items[pat.count];
        memset(it, 0, sizeof *it);
        it->min = it->max = 1;
        uint8_t c = p[i++];
        if (c == '^') it->kind = 1;
        else if (c == '$') it->kind = 2;
        else if (c == '|') it->kind = 4;
        else if (c == '\\' && i < n && p[i] == 'b') { it->kind = 3; i++; }
        else if (c == '\\') {
            if (i >= n) return 0;
            uint8_t e = p[i++];
            if (!class_of(e, it->set, &it->wide)) put_byte(it->set, escaped(e));
        } else if (c == '.') {
            for (int b = 0; b < 256; b++) if (b != '\n' && b != '\r' && (b < 0x80 || b >= 0xC0)) put_byte(it->set, b);
            it->wide = 1;
        } else if (c == '[') {
            int negate = i < n && p[i] == '^';
            if (negate) i++;
            int any = 0;
            while (i < n && (p[i] != ']' || !any)) {
                any = 1;
                uint8_t a = p[i++];
                if (a == '\\' && i < n) {
                    uint8_t e = p[i++];
                    if (class_of(e, it->set, &it->wide)) continue;
                    a = escaped(e);
                }
                if (i + 1 < n && p[i] == '-' && p[i + 1] != ']') {
                    for (int b = a; b <= p[i + 1]; b++) put_byte(it->set, b);
                    i += 2;
                } else put_byte(it->set, a);
            }
            if (i >= n) return 0;
            i++;
            if (negate) {
                if (fold_case) both_cases(it->set);
                for (int k = 0; k < 32; k++) it->set[k] = (uint8_t)~it->set[k];
                it->set['\n' >> 3] &= (uint8_t)~(1 << ('\n' & 7));
                it->set['\r' >> 3] &= (uint8_t)~(1 << ('\r' & 7));
                for (int b = 0x80; b < 0xC0; b++) it->set[b >> 3] &= (uint8_t)~(1 << (b & 7));
                it->wide = 1;
            }
        } else if (c == '*' || c == '+' || c == '?' || c == '(' || c == ')') {
            return 0;
        } else {
            put_byte(it->set, c);
        }
        if (!it->kind) {
            if (fold_case) both_cases(it->set);
            if (i < n && (p[i] == '*' || p[i] == '+' || p[i] == '?')) {
                it->min = p[i] == '+';
                it->max = p[i] == '?' ? 1 : INT32_MAX;
                i++;
                if (i < n && (p[i] == '*' || p[i] == '+' || p[i] == '?')) return 0;
            }
        }
        pat.count++;
    }
    return pat.count > 0;
}

uint32_t blood_bn_pattern(const uint8_t *needle, size_t n, uint32_t flags) {
    if (n == pat.n && flags == pat.flags && n && !memcmp(needle, pat.text, n)) return pat.ok;
    pat.ok = 0;
    pat.n = 0;
    pat.flags = flags;
    if (!n || n > sizeof pat.text) return 0;
    if (flags & F_REGEX) {
        pat.ok = compile(needle, n, !(flags & F_CASE));
        memset(pat.first, 0, sizeof pat.first);
        int start = 1;
        for (int i = 0; i < pat.count && pat.ok; i++) {
            Item *it = &pat.items[i];
            if (it->kind == 4) { start = 1; continue; }
            if (!start) continue;
            if (it->kind || !it->min) memset(pat.first, 0xFF, sizeof pat.first);
            else for (int k = 0; k < 4; k++) { uint64_t v; memcpy(&v, it->set + 8 * k, 8); pat.first[k] |= v; }
            start = 0;
        }
    } else {
        pat.ok = 1;
    }
    memcpy(pat.text, needle, n);
    pat.n = n;
    return pat.ok;
}

static const uint8_t *run(int i, const uint8_t *base, const uint8_t *p, const uint8_t *end, int *budget) {
    for (;;) {
        if (i >= pat.count || pat.items[i].kind == 4) return p;
        if (--*budget < 0) return NULL;
        const Item *it = &pat.items[i];
        if (it->kind == 1) { if (p != base && p[-1] != '\n') return NULL; i++; continue; }
        if (it->kind == 2) { if (p != end && *p != '\n' && *p != '\r') return NULL; i++; continue; }
        if (it->kind == 3) {
            int before = p > base && word_byte(p[-1]), after = p < end && word_byte(*p);
            if (before == after) return NULL;
            i++;
            continue;
        }
        if (it->min == 1 && it->max == 1) {
            if (p >= end || !has_byte(it->set, *p)) return NULL;
            p++;
            if (it->wide) while (p < end && (p[-1] & 0x80) && (*p & 0xC0) == 0x80) p++;
            i++;
            continue;
        }
        const uint8_t *q = p;
        int got = 0;
        while (got < it->max && q < end && has_byte(it->set, *q) && got < REACH) {
            q++;
            if (it->wide) while (q < end && (q[-1] & 0x80) && (*q & 0xC0) == 0x80) q++;
            got++;
        }
        while (got >= it->min) {
            const uint8_t *r = run(i + 1, base, q, end, budget);
            if (r) return r;
            if (!got || *budget < 0) break;
            q--;
            if (it->wide) while (q > p && (*q & 0xC0) == 0x80) q--;
            got--;
        }
        return NULL;
    }
}

static size_t match_in(const uint8_t *buf, size_t size, size_t from, size_t starts, size_t *len) {
    if (!pat.ok) return SIZE_MAX;
    const uint8_t *end = buf + size;
    if (pat.flags & F_REGEX) {
        for (size_t at = from; at < starts; at++) {
            if (!(pat.first[buf[at] >> 6] >> (buf[at] & 63) & 1)) continue;
            if ((buf[at] & 0xC0) == 0x80) continue;
            int budget = 100000;
            for (int i = 0; i < pat.count; i++) {
                if (i && pat.items[i - 1].kind != 4) continue;
                const uint8_t *r = run(i, buf, buf + at, end, &budget);
                if (r && r > buf + at && (!(pat.flags & F_WORD) || ((at == 0 || !word_byte(buf[at - 1])) && (r == end || !word_byte(*r))))) {
                    *len = (size_t)(r - (buf + at));
                    return at;
                }
            }
        }
        return SIZE_MAX;
    }
    static uint8_t key[4096];
    size_t n = pat.n;
    memcpy(key, pat.text, n);
    if (!(pat.flags & F_CASE)) fold(key, n);
    if (n > size) return SIZE_MAX;
    size_t stop = starts < size - n + 1 ? starts : size - n + 1;
    const uint8_t *p = buf + from;
    while (p < buf + stop && (p = memchr(p, key[0], (size_t)(buf + stop - p)))) {
        size_t at = (size_t)(p - buf);
        if (!memcmp(p, key, n) && (!(pat.flags & F_WORD) || ((at == 0 || !word_byte(buf[at - 1])) && (at + n == size || !word_byte(buf[at + n]))))) {
            *len = n;
            return at;
        }
        p++;
    }
    return SIZE_MAX;
}

static size_t load_chunk(Doc *d, uint8_t *buf, uint64_t at, uint64_t starts, uint64_t all, size_t *lead) {
    *lead = at > 0;
    uint64_t to = at + starts + REACH < all ? at + starts + REACH : all;
    size_t n = (size_t)(to - (at - *lead));
    copy_range(d, at - *lead, n, buf);
    if (!(pat.flags & (F_CASE | F_REGEX))) fold(buf, n);
    return n;
}
#define CHUNK_ROOM (CHUNK + REACH + 8)

uint64_t blood_bn_find(uint32_t h, const uint8_t *needle, size_t n, uint64_t from, uint32_t forward, uint32_t flags) {
    Doc *d = get(h);
    uint64_t all = total();
    found_len = 0;
    if (!d || !blood_bn_pattern(needle, n, flags) || !all) return NONE;
    static uint8_t *buf;
    if (!buf) buf = malloc(CHUNK_ROOM);
    if (!buf) return NONE;
    uint64_t end = from > all ? all : from;
    for (;;) {
        uint64_t at, starts;
        if (forward) {
            if (from >= all) break;
            at = from;
            starts = all - at < CHUNK ? all - at : CHUNK;
            from += starts;
        } else {
            if (!end) break;
            at = end > CHUNK ? end - CHUNK : 0;
            starts = end - at;
            end = at;
        }
        size_t lead, size = load_chunk(d, buf, at, starts, all, &lead);
        size_t pos = lead, len = 0, best = SIZE_MAX, best_len = 0;
        for (;;) {
            size_t m = match_in(buf, size, pos, lead + (size_t)starts, &len);
            if (m == SIZE_MAX) break;
            best = m;
            best_len = len;
            if (forward) break;
            pos = m + 1;
        }
        if (best != SIZE_MAX) {
            found_len = best_len;
            return at - lead + best;
        }
    }
    return NONE;
}

uint64_t blood_bn_match_in(const uint8_t *bytes, size_t n, uint64_t from) {
    static uint8_t line[1u << 16];
    if (!n || n > sizeof line || from >= n) return NONE;
    memcpy(line, bytes, n);
    if (!(pat.flags & (F_CASE | F_REGEX))) fold(line, n);
    size_t len = 0, m = match_in(line, n, (size_t)from, n, &len);
    if (m == SIZE_MAX) return NONE;
    found_len = len;
    return m;
}

static struct { uint64_t pos, count, before, mark, skip; int done; } tally;
#define TALLY_MOST 1000000

void blood_bn_count_start(uint64_t mark) {
    memset(&tally, 0, sizeof tally);
    tally.mark = mark;
}
uint32_t blood_bn_count_step(uint32_t h, uint32_t ms) {
    Doc *d = get(h);
    uint64_t all = total();
    static uint8_t *buf;
    if (!buf) buf = malloc(CHUNK_ROOM);
    if (!d || !buf || !pat.ok) return 1;
    uint64_t until = GetTickCount64() + ms;
    while (!tally.done) {
        if (tally.pos >= all || tally.count >= TALLY_MOST) { tally.done = 1; break; }
        uint64_t at = tally.pos, starts = all - at < CHUNK ? all - at : CHUNK;
        size_t lead, size = load_chunk(d, buf, at, starts, all, &lead);
        size_t pos = lead, len = 0;
        if (tally.skip > at) pos += (size_t)(tally.skip - at);
        while (tally.count < TALLY_MOST) {
            size_t m = match_in(buf, size, pos, lead + (size_t)starts, &len);
            if (m == SIZE_MAX) break;
            if (at - lead + m < tally.mark) tally.before++;
            tally.count++;
            pos = m + len;
            tally.skip = at - lead + pos;
        }
        tally.pos = at + starts;
        if (GetTickCount64() >= until) break;
    }
    return tally.done;
}
static uint64_t shown_rows;
void blood_bn_set_rows(uint64_t rows) { shown_rows = rows; }
uint64_t blood_bn_rows(void) { return shown_rows; }

uint64_t blood_bn_count_total(void) { return tally.count; }
uint64_t blood_bn_count_before(void) { return tally.before; }

typedef struct { const uint8_t *p; uint64_t len; } Span;

typedef struct SaveJob {
    wchar_t *target, *temp;
    Span *spans;
    uint32_t count;
    int encoding;
    uint64_t total;
    volatile LONG64 done;
    volatile LONG state;
    HANDLE thread;
    int ahead;
    volatile LONG cancel;
} SaveJob;

// The new file is in place at once. Getting it onto the disk takes longer and happens here; the
// old copy is kept until then, so a power cut cannot leave neither.
typedef struct { wchar_t *target, *aside; } Flush;
static DWORD WINAPI flush_job(void *arg) {
    Flush *x = arg;
    HANDLE f = CreateFileW(x->target, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, 0, NULL);
    int ok = f != INVALID_HANDLE_VALUE && FlushFileBuffers(f);
    if (f != INVALID_HANDLE_VALUE) CloseHandle(f);
    if (ok && x->aside) DeleteFileW(x->aside);
    free(x->target);
    free(x->aside);
    free(x);
    return 0;
}

static DWORD WINAPI write_job(void *arg) {
    SaveJob *j = arg;
    HANDLE f = CreateFileW(j->temp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    int ok = f != INVALID_HANDLE_VALUE, lost_any = 0;
    if (ok && j->encoding == 1) ok = put(f, "\xEF\xBB\xBF", 3);
    if (ok && j->encoding == 2) ok = put(f, "\xFF\xFE", 2);
    if (ok && j->encoding == 3) ok = put(f, "\xFE\xFF", 2);
    const uint32_t step = 1u << 22;
    if (j->encoding < 2) {
        for (uint32_t i = 0; ok && i < j->count; i++) {
            for (uint64_t at = 0; ok && !j->cancel && at < j->spans[i].len; ) {
                uint64_t n = j->spans[i].len - at < step ? j->spans[i].len - at : step;
                ok = put(f, j->spans[i].p + at, n);
                at += n;
                InterlockedExchangeAdd64(&j->done, (LONG64)n);
            }
        }
    } else {
        uint8_t *in = malloc(step + 8);
        wchar_t *w = malloc((size_t)(step + 8) * 2);
        char *out = malloc((size_t)(step + 8) * 2);
        ok = ok && in && w && out;
        uint64_t have = 0;
        uint32_t i = 0;
        uint64_t at = 0;
        while (ok && !j->cancel) {
            while (i < j->count && have < step) {
                uint64_t n = j->spans[i].len - at < step - have ? j->spans[i].len - at : step - have;
                memcpy(in + have, j->spans[i].p + at, (size_t)n);
                have += n;
                at += n;
                if (at == j->spans[i].len) { i++; at = 0; }
            }
            if (!have) break;
            uint64_t n = have;
            if (i < j->count) {
                while (n > have - 4 && (in[n - 1] & 0xC0) == 0x80) n--;
                if (in[n - 1] >= 0xC0) n--;
            }
            int units = MultiByteToWideChar(CP_UTF8, 0, (char *)in, (int)n, w, step + 8);
            if (j->encoding == 4) {
                BOOL lost = FALSE;
                int got = WideCharToMultiByte(CP_ACP, WC_NO_BEST_FIT_CHARS, w, units, out, (step + 8) * 2, NULL, &lost);
                if (lost) lost_any = 1;
                ok = !lost && put(f, out, got);
            } else {
                if (j->encoding == 3) for (int k = 0; k < units; k++) w[k] = (wchar_t)((w[k] >> 8) | (w[k] << 8));
                ok = put(f, w, (uint64_t)units * 2);
            }
            InterlockedExchangeAdd64(&j->done, (LONG64)n);
            memmove(in, in + n, (size_t)(have - n));
            have -= n;
        }
        free(in);
        free(w);
        free(out);
    }
    if (f != INVALID_HANDLE_VALUE) CloseHandle(f);
    InterlockedExchange(&j->state, ok ? 1 : lost_any ? 3 : 2);
    return 0;
}

static void free_job(SaveJob *j) {
    free(j->target);
    free(j->temp);
    free(j->spans);
    free(j);
}

uint32_t blood_bn_save_start(uint32_t h, const uint8_t *path, size_t len, uint32_t encoding, uint32_t ahead) {
    Doc *d = get(h);
    if (!d || d->job) return 0;
    SaveJob *j = calloc(1, sizeof *j);
    if (!j) return 0;
    j->target = wide(path, len);
    j->temp = j->target ? beside(j->target, L".bloodynotes~") : NULL;
    j->encoding = (int)encoding;
    j->ahead = (int)ahead;
    j->count = piece_count;
    j->spans = calloc((size_t)piece_count + 1, sizeof *j->spans);
    if (!j->temp || !j->spans) { free_job(j); return 0; }
    for (uint32_t i = 0; i < piece_count; i++) {
        j->spans[i] = (Span){ (pieces[i].src ? d->add : d->orig) + pieces[i].start, pieces[i].len };
        j->total += pieces[i].len;
    }
    j->thread = CreateThread(NULL, 0, write_job, j, 0, NULL);
    if (!j->thread) { free_job(j); return 0; }
    d->job = j;
    return 1;
}

uint32_t blood_bn_save_progress(uint32_t h) {
    Doc *d = get(h);
    if (!d || !d->job) return 100;
    if (d->job->state) return 100;
    uint32_t p = d->job->total ? (uint32_t)((uint64_t)d->job->done * 100 / d->job->total) : 0;
    return p > 99 ? 99 : p;
}

// Waits for the thread and puts the new file in place. The old one stays readable to us under
// another name, so the pieces and the undo history go on working.
static uint32_t end_job(Doc *d) {
    SaveJob *j = d->job;
    WaitForSingleObject(j->thread, INFINITE);
    CloseHandle(j->thread);
    uint32_t result = j->state == 1 ? 0 : j->state == 3 ? 3 : 2;
    if (!result) {
        static uint32_t serial;
        wchar_t suffix[48];
        swprintf(suffix, 48, L".bnold%lu-%u", GetCurrentProcessId(), ++serial);
        wchar_t *aside = beside(j->target, suffix);
        int exists = GetFileAttributesW(j->target) != INVALID_FILE_ATTRIBUTES;
        // Two renames. ReplaceFileW takes seconds on a file this size whose writes are still cached.
        int ok = exists ? aside && MoveFileW(j->target, aside) != 0 : 1;
        if (ok && !MoveFileW(j->temp, j->target)) {
            ok = 0;
            if (exists) MoveFileW(aside, j->target);
        }
        if (!ok) result = 2;
        else {
            if (exists && d->mapped && !d->old && d->source_path && !_wcsicmp(d->source_path, j->target)) d->old = _wcsdup(aside);
            wait_flush(d);
            Flush *x = calloc(1, sizeof *x);
            if (x) {
                x->target = _wcsdup(j->target);
                x->aside = exists ? _wcsdup(aside) : NULL;
                d->flusher = CreateThread(NULL, 0, flush_job, x, 0, NULL);
                if (!d->flusher) flush_job(x);
            }
            stamp(d, j->target);
            d->encoding = j->encoding;
            if (d->source_path && !_wcsicmp(d->source_path, j->target)) { free(d->source_path); d->source_path = NULL; }
        }
        free(aside);
    }
    if (result) DeleteFileW(j->temp);
    free_job(j);
    d->job = NULL;
    return result;
}

static void drop_job(Doc *d) {
    SaveJob *j = d->job;
    if (!j) return;
    InterlockedExchange(&j->cancel, 1);
    WaitForSingleObject(j->thread, INFINITE);
    CloseHandle(j->thread);
    DeleteFileW(j->temp);
    free_job(j);
    d->job = NULL;
}

static void finish_job(Doc *d) { if (d->job->ahead) drop_job(d); else end_job(d); }

void blood_bn_save_cancel(uint32_t h) { Doc *d = get(h); if (d) drop_job(d); }
void blood_bn_save_commit(uint32_t h) { Doc *d = get(h); if (d && d->job) d->job->ahead = 0; }
void blood_bn_shutdown(void) { for (uint32_t i = 0; i < DOCS; i++) if (docs[i].used) blood_bn_close(i + 1); }

uint32_t blood_bn_save_finish(uint32_t h) {
    Doc *d = get(h);
    return d && d->job ? end_job(d) : 2;
}

uint32_t blood_bn_rename(uint32_t h, const uint8_t *from, size_t from_len, const uint8_t *to, size_t to_len) {
    Doc *d = get(h);
    if (!d || d->job) return 0;
    wchar_t *a = wide(from, from_len), *b = wide(to, to_len);
    wait_flush(d);
    int ok = a && b && MoveFileW(a, b);
    if (ok && d->source_path && !_wcsicmp(d->source_path, a)) { free(d->source_path); d->source_path = _wcsdup(b); }
    free(a);
    free(b);
    return ok ? 1 : 0;
}

typedef struct { uint64_t at; uint32_t src; uint64_t start, len; } Write;
static Write *writes;
static uint32_t write_count, write_cap;

void blood_bn_writes_clear(void) { write_count = 0; }
void blood_bn_write(uint64_t at, uint32_t src, uint64_t start, uint64_t len) {
    if (write_count == write_cap) {
        uint32_t cap = write_cap ? write_cap * 2 : 256;
        Write *w = realloc(writes, cap * sizeof *w);
        if (!w) return;
        writes = w;
        write_cap = cap;
    }
    writes[write_count++] = (Write){ at, src, start, len };
}

uint32_t blood_bn_unchanged(uint32_t h, const uint8_t *path, size_t len) {
    Doc *d = get(h);
    wchar_t *w = wide(path, len);
    WIN32_FILE_ATTRIBUTE_DATA a;
    uint32_t same = d && w && GetFileAttributesExW(w, GetFileExInfoStandard, &a) &&
        (((uint64_t)a.nFileSizeHigh << 32) | a.nFileSizeLow) == d->disk_size && !CompareFileTime(&a.ftLastWriteTime, &d->disk_time);
    free(w);
    return same;
}

uint32_t blood_bn_journal(uint32_t h, const uint8_t *path, size_t len, uint64_t total_len) {
    Doc *d = get(h);
    wchar_t *target = wide(path, len);
    wchar_t *name = d && target ? beside(target, L".bnsave") : NULL;
    int ok = name != NULL;
    if (ok) {
        uint64_t bom = d->encoding == 1 ? 3 : 0, length = total_len + bom;
        uint32_t magic = JOURNAL, end = JOURNAL_END;
        HANDLE f = CreateFileW(name, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
        ok = f != INVALID_HANDLE_VALUE && put(f, &magic, 4) && put(f, &length, 8) && put(f, &write_count, 4);
        for (uint32_t i = 0; ok && i < write_count; i++) {
            uint64_t at = writes[i].at + bom;
            ok = put(f, &at, 8) && put(f, &writes[i].len, 8) && put(f, (writes[i].src ? d->add : d->orig) + writes[i].start, writes[i].len);
        }
        ok = ok && put(f, &end, 4) && FlushFileBuffers(f);
        if (f != INVALID_HANDLE_VALUE) CloseHandle(f);
        if (!ok) DeleteFileW(name);
    }
    free(name);
    free(target);
    return ok;
}

uint64_t blood_bn_keep(uint32_t h, uint64_t start, uint64_t len) {
    Doc *d = get(h);
    if (!d || !reserve(d, len)) return NONE;
    const uint8_t *p = source(d, 0, start, &len);
    memcpy(d->add + d->add_len, p, (size_t)len);
    d->add_len += len;
    index_added(d);
    index_added(d);
    return d->add_len - len;
}

uint32_t blood_bn_apply(uint32_t h, const uint8_t *path, size_t len, uint32_t ours) {
    Doc *d = get(h);
    wchar_t *target = wide(path, len);
    if (!d || !target) { free(target); return 2; }
    // A file that keeps its length stays mapped: the mapping shows what is written to it.
    uint64_t now = d->len + (d->orig - d->view);
    wchar_t *journal = beside(target, L".bnsave");
    HANDLE j = journal ? CreateFileW(journal, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL) : INVALID_HANDLE_VALUE;
    uint32_t head[3] = { 0 };
    DWORD got = 0;
    if (j != INVALID_HANDLE_VALUE) { ReadFile(j, head, 12, &got, NULL); CloseHandle(j); }
    free(journal);
    int remap = ours && !(got == 12 && (((uint64_t)head[2] << 32) | head[1]) == now);
    if (ours) stop_index(d);
    if (remap) { int encoding = d->encoding, crlf = d->crlf; release(d); d->encoding = encoding; d->crlf = crlf; }
    int ok = apply_journal(target);
    if (ours) {
        if (remap && !map_original(d, target)) ok = 0;
        else start_index(d);
    }
    if (ok) stamp(d, target);
    free(target);
    return ok ? 0 : 2;
}

static HWND window;

static RECT link_rects[256];
static int link_count;
void blood_bn_links_clear(void) { link_count = 0; }
void blood_bn_link(uint32_t x0, uint32_t y0, uint32_t x1, uint32_t y1) {
    if (link_count < 256) SetRect(&link_rects[link_count++], x0, y0, x1, y1);
}
static int over_link(HWND h) {
    POINT p;
    if (!GetCursorPos(&p) || !ScreenToClient(h, &p)) return 0;
    UINT dpi = GetDpiForWindow(h);
    if (dpi < 48) dpi = 96;
    p.x = p.x * 96 / (int)dpi;
    p.y = p.y * 96 / (int)dpi;
    for (int i = 0; i < link_count; i++) if (PtInRect(&link_rects[i], p)) return 1;
    return 0;
}
static char drops[1u << 16];
static uint32_t drops_len;

uint32_t blood_bn_copy(uint32_t h, uint64_t from, uint64_t n) {
    Doc *d = get(h);
    if (!d || !n || n > (512u << 20)) return 0;
    uint8_t *bytes = malloc((size_t)n);
    if (!bytes) return 0;
    copy_range(d, from, n, bytes);
    int units = MultiByteToWideChar(CP_UTF8, 0, (char *)bytes, (int)n, NULL, 0);
    HGLOBAL g = GlobalAlloc(GMEM_MOVEABLE, ((size_t)units + 1) * 2);
    wchar_t *w = g ? GlobalLock(g) : NULL;
    int ok = 0;
    if (w) {
        MultiByteToWideChar(CP_UTF8, 0, (char *)bytes, (int)n, w, units);
        w[units] = 0;
        GlobalUnlock(g);
        if (OpenClipboard(window)) {
            EmptyClipboard();
            ok = SetClipboardData(CF_UNICODETEXT, g) != NULL;
            CloseClipboard();
        }
    }
    if (!ok && g) GlobalFree(g);
    free(bytes);
    return ok;
}

static DWORD pasted_seq;
static uint32_t pasted_doc;
static uint64_t pasted_start, pasted_len;
static uint64_t paste_at;
uint64_t blood_bn_paste_start(void) { return paste_at; }
static void pasted_gone(uint32_t h) { if (pasted_doc == h) pasted_len = 0; }

static size_t to_utf8(const wchar_t *w, size_t units, uint8_t *out, int crlf) {
    uint8_t *o = out;
    size_t i = 0;
    while (i < units) {
        while (i + 4 <= units) {
            uint64_t four;
            memcpy(&four, w + i, 8);
            if (four & 0xFF80FF80FF80FF80ull) break;
            wchar_t a = w[i], b = w[i + 1], c = w[i + 2], e = w[i + 3];
            if (a < 32 || b < 32 || c < 32 || e < 32) break;
            o[0] = (uint8_t)a; o[1] = (uint8_t)b; o[2] = (uint8_t)c; o[3] = (uint8_t)e;
            o += 4;
            i += 4;
        }
        if (i >= units) break;
        uint32_t c = w[i++];
        if (c == '\r' || c == '\n') {
            if (c == '\r' && i < units && w[i] == '\n') i++;
            if (crlf) *o++ = '\r';
            *o++ = '\n';
        } else if (c < 0x80) {
            *o++ = (uint8_t)c;
        } else if (c < 0x800) {
            *o++ = (uint8_t)(0xC0 | c >> 6);
            *o++ = (uint8_t)(0x80 | (c & 63));
        } else if (c >= 0xD800 && c < 0xDC00 && i < units && w[i] >= 0xDC00 && w[i] < 0xE000) {
            c = 0x10000 + ((c - 0xD800) << 10) + (w[i++] - 0xDC00);
            *o++ = (uint8_t)(0xF0 | c >> 18);
            *o++ = (uint8_t)(0x80 | (c >> 12 & 63));
            *o++ = (uint8_t)(0x80 | (c >> 6 & 63));
            *o++ = (uint8_t)(0x80 | (c & 63));
        } else {
            if (c >= 0xD800 && c < 0xE000) c = 0xFFFD;
            *o++ = (uint8_t)(0xE0 | c >> 12);
            *o++ = (uint8_t)(0x80 | (c >> 6 & 63));
            *o++ = (uint8_t)(0x80 | (c & 63));
        }
    }
    return (size_t)(o - out);
}

static uint64_t add_wide(Doc *d, const wchar_t *w, size_t units) {
    uint64_t from = d->add_len;
    size_t at = 0;
    while (at < units) {
        size_t n = units - at < (1u << 20) ? units - at : (1u << 20);
        // Neither a surrogate pair nor a line ending is split between two rounds.
        while (n > 1 && at + n < units && (w[at + n - 1] == L'\r' || (w[at + n - 1] >= 0xD800 && w[at + n - 1] < 0xDC00))) n--;
        if (!reserve(d, (uint64_t)n * 3)) { d->add_len = from; return 0; }
        d->add_len += to_utf8(w + at, n, d->add + d->add_len, d->crlf);
        at += n;
    }
    index_added(d);
    return d->add_len - from;
}

uint64_t blood_bn_paste(uint32_t h) {
    Doc *d = get(h);
    if (!d) return 0;
    DWORD seq = GetClipboardSequenceNumber();
    if (seq && seq == pasted_seq && h == pasted_doc && pasted_len && pasted_start + pasted_len <= d->add_len) {
        paste_at = pasted_start;
        return pasted_len;
    }
    if (!OpenClipboard(window)) return 0;
    uint64_t out = 0;
    HANDLE g = GetClipboardData(CF_UNICODETEXT);
    wchar_t *w = g ? GlobalLock(g) : NULL;
    if (w) {
        paste_at = d->add_len;
        out = add_wide(d, w, wcslen(w));
        GlobalUnlock(g);
    }
    CloseClipboard();
    pasted_seq = seq;
    pasted_doc = h;
    pasted_start = paste_at;
    pasted_len = out;
    return out;
}

uint32_t blood_bn_dialog(uint32_t save, const uint8_t *name, size_t len) {
    static wchar_t file[32768];
    wchar_t *w = wide(name, len);
    file[0] = 0;
    if (w && save) lstrcpynW(file, w, 32768);
    free(w);
    OPENFILENAMEW o = { sizeof o };
    o.hwndOwner = window;
    o.lpstrFilter = L"Rich text (*.rtf)\0*.rtf\0Text documents (*.txt)\0*.txt\0All files (*.*)\0*.*\0";
    size_t end = wcslen(file);
    o.nFilterIndex = end > 4 && !_wcsicmp(file + end - 4, L".rtf") ? 1 : end > 4 && !_wcsicmp(file + end - 4, L".txt") ? 2 : 3;
    o.lpstrFile = file;
    o.nMaxFile = 32768;
    o.lpstrDefExt = L"txt";
    o.Flags = OFN_EXPLORER | OFN_NOCHANGEDIR | (save ? OFN_OVERWRITEPROMPT : OFN_FILEMUSTEXIST);
    BOOL ok = save ? GetSaveFileNameW(&o) : GetOpenFileNameW(&o);
    stage_len = 0;
    return ok ? stage_wide(file) : 0;
}

uint32_t blood_bn_ask(const uint8_t *text, size_t len) {
    wchar_t *w = wide(text, len);
    int r = MessageBoxW(window, w ? w : L"", L"Bloodynotes", MB_YESNOCANCEL | MB_ICONWARNING);
    free(w);
    return r == IDYES ? 1 : r == IDNO ? 2 : 0;
}

uint32_t blood_bn_stamp(void) {
    wchar_t t[64] = L"", d[64] = L"", all[140];
    GetTimeFormatEx(LOCALE_NAME_USER_DEFAULT, TIME_NOSECONDS, NULL, NULL, t, 64);
    GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, DATE_SHORTDATE, NULL, NULL, d, 64, NULL);
    swprintf(all, 140, L"%ls %ls", t, d);
    return stage_wide(all);
}

uint64_t blood_bn_uptime(void) {
    FILETIME created, x, y, z, now;
    if (!GetProcessTimes(GetCurrentProcess(), &created, &x, &y, &z)) return 0;
    GetSystemTimeAsFileTime(&now);
    ULARGE_INTEGER a = { { created.dwLowDateTime, created.dwHighDateTime } };
    ULARGE_INTEGER b = { { now.dwLowDateTime, now.dwHighDateTime } };
    return (b.QuadPart - a.QuadPart) / 10000;
}

void *blood_win_hwnd_for_host(uint64_t host);
uint32_t blood_win_set_titlebar(void *hwnd, float height_pt, uint32_t flags,
                                const float *client_rects_xywh, uint32_t rect_count);

#define OPEN_FILES 0x424E4F50u
#define MARK L"BloodynotesMain"

// Where the mouse last was, straight from Windows: the UI library replays older positions after a
// redraw, which made dragged things trail and jump back.
static int mouse_x, mouse_y, mouse_seen;

static int in_points(int px) {
    UINT dpi = window ? GetDpiForWindow(window) : 96;
    return MulDiv(px, 96, dpi ? (int)dpi : 96);
}
// Kept positive for Blood: the true value plus 1000000, or 0 when the mouse has not been seen.
uint32_t blood_bn_mouse_x(void) { return mouse_seen ? (uint32_t)(in_points(mouse_x) + 1000000) : 0; }
uint32_t blood_bn_mouse_y(void) { return mouse_seen ? (uint32_t)(in_points(mouse_y) + 1000000) : 0; }

static int place_file(wchar_t *path) {
    wchar_t data[MAX_PATH];
    DWORD n = GetEnvironmentVariableW(L"APPDATA", data, MAX_PATH);
    if (!n || n >= MAX_PATH) return 0;
    _snwprintf(path, MAX_PATH - 1, L"%ls\\Bloodynotes", data);
    path[MAX_PATH - 1] = 0;
    CreateDirectoryW(path, NULL);
    return wcscat_s(path, MAX_PATH, L"\\window.bin") == 0;
}

static void place_save(HWND h) {
    wchar_t path[MAX_PATH];
    WINDOWPLACEMENT at = { sizeof at };
    if (!GetWindowPlacement(h, &at) || !place_file(path)) return;
    HANDLE f = CreateFileW(path, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (f == INVALID_HANDLE_VALUE) return;
    DWORD done;
    WriteFile(f, &at, sizeof at, &done, NULL);
    CloseHandle(f);
}

static void place_restore(HWND h) {
    wchar_t path[MAX_PATH];
    WINDOWPLACEMENT at;
    if (!place_file(path)) return;
    HANDLE f = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (f == INVALID_HANDLE_VALUE) return;
    DWORD got = 0;
    BOOL ok = ReadFile(f, &at, sizeof at, &got, NULL) && got == sizeof at && at.length == sizeof at;
    CloseHandle(f);
    // A screen that is no longer there would leave the window out of reach.
    if (!ok || !MonitorFromRect(&at.rcNormalPosition, MONITOR_DEFAULTTONULL)) return;
    at.showCmd = at.showCmd == SW_SHOWMAXIMIZED || (at.showCmd == SW_SHOWMINIMIZED && (at.flags & WPF_RESTORETOMAXIMIZED))
        ? SW_SHOWMAXIMIZED : SW_SHOWNORMAL;
    SetWindowPlacement(h, &at);
}

static LRESULT CALLBACK watch(HWND h, UINT m, WPARAM wp, LPARAM lp, UINT_PTR id, DWORD_PTR data) {
    if (m == WM_MOUSEMOVE || m == WM_LBUTTONDOWN || m == WM_LBUTTONUP) {
        mouse_x = (short)LOWORD(lp);
        mouse_y = (short)HIWORD(lp);
        mouse_seen = 1;
    }
    if (m == WM_SETCURSOR && LOWORD(lp) == HTCLIENT && over_link(h)) { SetCursor(LoadCursorW(NULL, IDC_HAND)); return TRUE; }
    (void)id; (void)data;
    if (m == WM_EXITSIZEMOVE || m == WM_CLOSE) place_save(h);
    if (m == WM_GETMINMAXINFO) {
        LRESULT r = DefSubclassProc(h, m, wp, lp);
        UINT scale = GetDpiForWindow(h);
        if (!scale) scale = 96;
        MINMAXINFO *limits = (MINMAXINFO *)lp;
        limits->ptMinTrackSize.x = MulDiv(540, scale, 96);
        limits->ptMinTrackSize.y = MulDiv(380, scale, 96);
        return r;
    }
    if (m == WM_COPYDATA) {
        COPYDATASTRUCT *c = (COPYDATASTRUCT *)lp;
        if (c->dwData == OPEN_FILES) {
            if (c->cbData && drops_len + c->cbData < sizeof drops) {
                memcpy(drops + drops_len, c->lpData, c->cbData);
                drops_len += c->cbData;
            }
            if (IsIconic(h)) ShowWindow(h, SW_RESTORE);
            SetForegroundWindow(h);
            return TRUE;
        }
    }
    if (m == WM_DROPFILES) {
        HDROP drop = (HDROP)wp;
        UINT n = DragQueryFileW(drop, 0xFFFFFFFF, NULL, 0);
        for (UINT i = 0; i < n; i++) {
            static wchar_t path[32768];
            if (!DragQueryFileW(drop, i, path, 32768)) continue;
            int got = WideCharToMultiByte(CP_UTF8, 0, path, -1, drops + drops_len, (int)(sizeof drops - drops_len), NULL, NULL);
            if (got <= 1) continue;
            drops_len += got - 1;
            drops[drops_len++] = '\n';
        }
        DragFinish(drop);
        return 0;
    }
    return DefSubclassProc(h, m, wp, lp);
}

void blood_bn_window(uint64_t host) {
    HWND h = (HWND)blood_win_hwnd_for_host(host);
    if (!h || h == window) return;
    window = h;
    SetWindowSubclass(h, watch, 1, 0);
    place_restore(h);
    DragAcceptFiles(h, TRUE);
    SetPropW(h, MARK, (HANDLE)1);
    HICON big = LoadImageW(GetModuleHandleW(NULL), MAKEINTRESOURCEW(1), IMAGE_ICON, 32, 32, 0);
    HICON little = LoadImageW(GetModuleHandleW(NULL), MAKEINTRESOURCEW(1), IMAGE_ICON, 16, 16, 0);
    if (big) SendMessageW(h, WM_SETICON, ICON_BIG, (LPARAM)big);
    if (little) SendMessageW(h, WM_SETICON, ICON_SMALL, (LPARAM)little);
}

static BOOL CALLBACK find_open(HWND h, LPARAM out) {
    if (GetPropW(h, MARK)) { *(HWND *)out = h; return FALSE; }
    return TRUE;
}

uint32_t blood_bn_forward(const uint8_t *paths, size_t len) {
    HWND other = NULL;
    EnumWindows(find_open, (LPARAM)&other);
    if (!other) return 0;
    DWORD pid = 0;
    GetWindowThreadProcessId(other, &pid);
    AllowSetForegroundWindow(pid);
    COPYDATASTRUCT c = { OPEN_FILES, (DWORD)len, (void *)paths };
    DWORD_PTR result = 0;
    return SendMessageTimeoutW(other, WM_COPYDATA, 0, (LPARAM)&c, SMTO_ABORTIFHUNG, 2000, &result) && result;
}

uint32_t blood_bn_full(const uint8_t *path, size_t len) {
    wchar_t *w = wide(path, len);
    static wchar_t full[32768];
    DWORD n = w ? GetFullPathNameW(w, 32768, full, NULL) : 0;
    free(w);
    stage_len = 0;
    return n && n < 32768 ? stage_wide(full) : 0;
}

void blood_bn_new_window(void) {
    wchar_t exe[MAX_PATH];
    if (GetModuleFileNameW(NULL, exe, MAX_PATH)) ShellExecuteW(NULL, NULL, exe, L"--new", NULL, SW_SHOWNORMAL);
}

void blood_bn_browse(const uint8_t *url, size_t len) {
    wchar_t *w = wide(url, len);
    if (w && (!_wcsnicmp(w, L"http://", 7) || !_wcsnicmp(w, L"https://", 8) || !_wcsnicmp(w, L"mailto:", 7)))
        ShellExecuteW(window, NULL, w, NULL, NULL, SW_SHOWNORMAL);
    free(w);
}

static ISpellChecker *checker;

static ISpellChecker *spelling(void) {
    static int tried;
    if (!tried) {
        tried = 1;
        CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
        ISpellCheckerFactory *factory = NULL;
        static const GUID clsid = { 0x7AB36653, 0x1796, 0x484B, { 0xBD, 0xFA, 0xE7, 0x4F, 0x1D, 0xB7, 0xC1, 0xDC } };
        static const GUID iid = { 0x8E018A9D, 0x2415, 0x4677, { 0xBF, 0x08, 0x79, 0x4E, 0xA6, 0x1F, 0x94, 0xBB } };
        if (SUCCEEDED(CoCreateInstance(&clsid, NULL, CLSCTX_INPROC_SERVER, &iid, (void **)&factory))) {
            wchar_t lang[LOCALE_NAME_MAX_LENGTH] = L"en-US";
            GetUserDefaultLocaleName(lang, LOCALE_NAME_MAX_LENGTH);
            if (FAILED(factory->lpVtbl->CreateSpellChecker(factory, lang, &checker)))
                factory->lpVtbl->CreateSpellChecker(factory, L"en-US", &checker);
            factory->lpVtbl->Release(factory);
        }
    }
    return checker;
}

static uint32_t wrong[128];
static uint32_t wrong_count;

uint32_t blood_bn_spell(const uint8_t *text, size_t len) {
    wrong_count = 0;
    ISpellChecker *c = spelling();
    wchar_t *w = c && len < 16384 ? wide(text, len) : NULL;
    if (!w) return 0;
    IEnumSpellingError *errors = NULL;
    if (SUCCEEDED(c->lpVtbl->Check(c, w, &errors))) {
        ISpellingError *e = NULL;
        while (wrong_count + 2 <= 128 && errors->lpVtbl->Next(errors, &e) == S_OK) {
            ULONG at = 0, n = 0;
            e->lpVtbl->get_StartIndex(e, &at);
            e->lpVtbl->get_Length(e, &n);
            e->lpVtbl->Release(e);
            int from = at ? WideCharToMultiByte(CP_UTF8, 0, w, (int)at, NULL, 0, NULL, NULL) : 0;
            int size = WideCharToMultiByte(CP_UTF8, 0, w + at, (int)n, NULL, 0, NULL, NULL);
            wrong[wrong_count++] = (uint32_t)from;
            wrong[wrong_count++] = (uint32_t)(from + size);
        }
        errors->lpVtbl->Release(errors);
    }
    free(w);
    return wrong_count / 2;
}
uint32_t blood_bn_wrong(uint32_t i) { return i < wrong_count ? wrong[i] : 0; }

uint32_t blood_bn_suggest(const uint8_t *word, size_t len) {
    stage_len = 0;
    ISpellChecker *c = spelling();
    wchar_t *w = c ? wide(word, len) : NULL;
    if (!w) return 0;
    IEnumString *list = NULL;
    if (SUCCEEDED(c->lpVtbl->Suggest(c, w, &list)) && list) {
        LPOLESTR s = NULL;
        for (int i = 0; i < 5 && list->lpVtbl->Next(list, 1, &s, NULL) == S_OK; i++) {
            int n = WideCharToMultiByte(CP_UTF8, 0, s, -1, (char *)stage + stage_len, (int)(sizeof stage - stage_len), NULL, NULL);
            if (n > 1) { stage_len += n - 1; stage[stage_len++] = '\n'; }
            CoTaskMemFree(s);
        }
        list->lpVtbl->Release(list);
    }
    free(w);
    return stage_len;
}

uint32_t blood_bn_print(const uint8_t *title, size_t len) {
    uint64_t n = total();
    Doc *d = NULL;
    for (int i = 0; i < DOCS; i++) if (docs[i].used && docs[i].printing) d = &docs[i];
    if (!d) return 2;
    d->printing = 0;
    if (n > (16u << 20)) return 1;
    PRINTDLGW p = { sizeof p };
    p.hwndOwner = window;
    p.Flags = PD_RETURNDC | PD_NOSELECTION | PD_NOPAGENUMS;
    if (!PrintDlgW(&p) || !p.hDC) return 0;
    uint8_t *bytes = malloc((size_t)n + 1);
    wchar_t *w = bytes ? malloc(((size_t)n + 1) * 2) : NULL;
    uint32_t result = 2;
    if (w) {
        copy_range(d, 0, n, bytes);
        int units = n ? MultiByteToWideChar(CP_UTF8, 0, (char *)bytes, (int)n, w, (int)n) : 0;
        HDC dc = p.hDC;
        int dpi = GetDeviceCaps(dc, LOGPIXELSY);
        HFONT font = CreateFontW(-MulDiv(10, dpi, 72), 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, 0, FIXED_PITCH, L"Consolas");
        wchar_t *name = wide(title, len);
        DOCINFOW info = { sizeof info, name ? name : L"Bloodynotes" };
        if (StartDocW(dc, &info) > 0 && StartPage(dc) > 0) {
            HGDIOBJ before = SelectObject(dc, font);
            TEXTMETRICW tm;
            GetTextMetricsW(dc, &tm);
            int margin = dpi * 3 / 4, width = GetDeviceCaps(dc, HORZRES) - 2 * margin, height = GetDeviceCaps(dc, VERTRES) - 2 * margin;
            int columns = width / (tm.tmAveCharWidth ? tm.tmAveCharWidth : 1), y = 0, i = 0;
            if (columns < 8) columns = 8;
            while (i < units) {
                int end = i;
                while (end < units && w[end] != L'\n' && end - i < columns) end++;
                int next = end < units && w[end] == L'\n' ? end + 1 : end;
                int shown = end - i;
                while (shown && w[i + shown - 1] == L'\r') shown--;
                if (y + tm.tmHeight > height) {
                    EndPage(dc);
                    StartPage(dc);
                    SelectObject(dc, font);
                    y = 0;
                }
                TabbedTextOutW(dc, margin, margin + y, w + i, shown, 0, NULL, margin);
                y += tm.tmHeight;
                i = next;
            }
            SelectObject(dc, before);
            EndPage(dc);
            EndDoc(dc);
            result = 0;
        }
        free(name);
        DeleteObject(font);
    }
    free(w);
    free(bytes);
    DeleteDC(p.hDC);
    return result;
}
void blood_bn_printing(uint32_t h) { Doc *d = get(h); if (d) d->printing = 1; }

uint32_t blood_bn_drops(void) {
    uint32_t n = drops_len;
    if (!n) return 0;
    memcpy(stage, drops, n);
    stage_len = n;
    drops_len = 0;
    return n;
}

uint32_t blood_bn_size(void) {
    RECT rc;
    if (!window || !GetClientRect(window, &rc)) return 0;
    UINT dpi = GetDpiForWindow(window);
    if (dpi < 48) dpi = 96;
    return (uint32_t)(rc.right * 96 / (int)dpi) | ((uint32_t)(rc.bottom * 96 / (int)dpi) << 16);
}

uint32_t blood_bn_width(void) {
    RECT rc;
    if (!window || !GetClientRect(window, &rc)) return 1100;
    UINT dpi = GetDpiForWindow(window);
    if (dpi < 48) dpi = 96;
    return (uint32_t)((rc.right - rc.left) * 96 / dpi);
}

void blood_bn_titlebar(uint32_t strip) {
    if (!window) return;
    if (!strip) { blood_win_set_titlebar(window, 0.0f, 0, NULL, 0); return; }
    float rect[4] = { 38.0f, 5.0f, (float)strip, 39.0f };
    blood_win_set_titlebar(window, 44.0f, 0, rect, 1);
}

// The first column is what view.blood is written in; the others are Bloodyfiles' themes in the
// order of its settings (its win/extra.c has the same values).
static const uint32_t shades[][6] = {
    // as written, Ember,   Crimson,  Graphite, Midnight, Forest
    { 0x120809, 0x201B1C, 0x120809, 0x202020, 0x171B24, 0x171E1A },
    { 0x190B0D, 0x1A1718, 0x190B0D, 0x191919, 0x12151D, 0x121813 },
    { 0x35191D, 0x312C2D, 0x35191D, 0x2E2E2E, 0x2A3040, 0x29352C },
    { 0x482228, 0x3F393A, 0x482228, 0x3D3D3D, 0x3A4256, 0x39493D },
    { 0x24121A, 0x2B2627, 0x24121A, 0x2B2B2B, 0x202532, 0x202A23 },
    { 0x2E1519, 0x2E292A, 0x2E1519, 0x2D2D2D, 0x232939, 0x232D26 },
    { 0x27110F, 0x302A2B, 0x27110F, 0x2F2F2F, 0x252C3C, 0x25302A },
    { 0x3A181D, 0x403537, 0x3A181D, 0x3D3D3D, 0x2F3A55, 0x304437 },
    { 0xF4E9E7, 0xF3F1F1, 0xF4E9E7, 0xF2F2F2, 0xECF0F8, 0xECF4EE },
    { 0xC3ABAA, 0xC4BEBF, 0xC3ABAA, 0xC0C0C0, 0xB4BDD0, 0xB3C4B8 },
    { 0x8C6E70, 0x928B8C, 0x8C6E70, 0x8C8C8C, 0x7F89A0, 0x7D9184 },
    { 0x5C4244, 0x625C5D, 0x5C4244, 0x5E5E5E, 0x50586B, 0x4F5F54 },
    { 0xF0525B, 0xE0626B, 0xF0525B, 0xB0B0B0, 0x6B9BFF, 0x5CC98A },
    { 0xFF3B3B, 0xE0626B, 0xFF3B3B, 0xC8C8C8, 0x6B9BFF, 0x5CC98A },
    { 0x6E4A50, 0x6A5C5E, 0x6E4A50, 0x606060, 0x4C5878, 0x4A604F },
    { 0x7A1F29, 0x6A3238, 0x7A1F29, 0x4A4A4A, 0x2C4A86, 0x27603F },
    { 0x4E2A14, 0x4A3320, 0x4E2A14, 0x4E4320, 0x4E4320, 0x4E4320 },
    { 0x1B0D10, 0x242021, 0x1B0D10, 0x252525, 0x1B1F2A, 0x1A231D },
    { 0x6A333B, 0x5A5254, 0x6A333B, 0x5A5A5A, 0x4C5878, 0x4A604F },
};
static uint32_t theme;
static ULONGLONG theme_looked;

void blood_bn_theme_look(void) {
    ULONGLONG now = GetTickCount64();
    if (theme_looked && now - theme_looked < 500) return;
    theme_looked = now;
    wchar_t path[MAX_PATH + 40];
    DWORD n = GetEnvironmentVariableW(L"APPDATA", path, MAX_PATH);
    if (!n || n >= MAX_PATH) return;
    wcscat(path, L"\\Bloodyfiles\\settings.ini");
    HANDLE f = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, 0, NULL);
    if (f == INVALID_HANDLE_VALUE) return;
    char text[4096];
    DWORD got = 0;
    BOOL ok = ReadFile(f, text, sizeof text - 1, &got, NULL);
    CloseHandle(f);
    if (!ok) return;
    text[got] = 0;
    const char *at = text;
    uint32_t found = 0;
    while (at) {
        if (!strncmp(at, "theme=", 6)) { found = (uint32_t)atoi(at + 6); break; }
        at = strchr(at, '\n');
        if (at) at++;
    }
    theme = found < 5 ? found : 0;
}

uint32_t blood_bn_tint(uint32_t rgb) {
    if (!theme_looked) blood_bn_theme_look();
    for (size_t i = 0; i < sizeof shades / sizeof *shades; i++)
        if (shades[i][0] == rgb) return shades[i][theme + 1];
    return rgb;
}
