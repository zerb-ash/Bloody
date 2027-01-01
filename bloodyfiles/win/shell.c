#define COBJMACROS
#include <windows.h>
#include <stdio.h>
#include <dwmapi.h>
#include <commctrl.h>
#include <shellapi.h>
#include <shlobj.h>
#include <shlwapi.h>
#include <ole2.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

void *blood_win_hwnd_for_host(uint64_t host);

static wchar_t *wide(const uint8_t *s, size_t len) {
    if (len == 0 || len > 0x100000) return NULL;
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)s, (int)len, NULL, 0);
    if (n <= 0) return NULL;
    wchar_t *w = calloc((size_t)n + 1, sizeof *w);
    if (w) MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)s, (int)len, w, n);
    return w;
}

static HWND drop_window;

static UINT drop_dpi(void) {
    UINT dpi = drop_window ? GetDpiForWindow(drop_window) : GetDpiForSystem();
    return dpi < 48 ? 96 : dpi;
}

void *blood_bf_window(void) { return drop_window; }

static char *drop_paths;
static uint32_t drop_len, drop_keys, drop_ready;
static float drop_x, drop_y;

static void keep_drop(IDataObject *data) {
    FORMATETC f = { CF_HDROP, NULL, DVASPECT_CONTENT, -1, TYMED_HGLOBAL };
    STGMEDIUM m = { 0 };
    if (FAILED(IDataObject_GetData(data, &f, &m))) return;
    HDROP drop = (HDROP)m.hGlobal;
    UINT count = DragQueryFileW(drop, 0xFFFFFFFF, NULL, 0);
    size_t cap = 0x100000, used = 0;
    char *out = malloc(cap);
    wchar_t one[4096];
    for (UINT i = 0; out && i < count; i++) {
        if (!DragQueryFileW(drop, i, one, 4096)) continue;
        int n = WideCharToMultiByte(CP_UTF8, 0, one, -1, out + used + (used ? 1 : 0), (int)(cap - used - 1), NULL, NULL);
        if (n <= 1) break;
        if (used) out[used++] = '\n';
        used += (size_t)n - 1;
    }
    ReleaseStgMedium(&m);
    free(drop_paths);
    drop_paths = out;
    drop_len = (uint32_t)used;
}

static HRESULT STDMETHODCALLTYPE query(IDropTarget *self, REFIID id, void **out) {
    if (IsEqualIID(id, &IID_IUnknown) || IsEqualIID(id, &IID_IDropTarget)) { *out = self; return S_OK; }
    *out = NULL;
    return E_NOINTERFACE;
}
static ULONG STDMETHODCALLTYPE add_ref(IDropTarget *self) { (void)self; return 2; }
static ULONG STDMETHODCALLTYPE release(IDropTarget *self) { (void)self; return 1; }

static DWORD cursor_effect(DWORD keys, DWORD allowed) {
    DWORD want = (keys & MK_CONTROL) ? DROPEFFECT_COPY : DROPEFFECT_MOVE;
    return (allowed & want) ? want : (allowed & DROPEFFECT_COPY);
}
static HRESULT STDMETHODCALLTYPE enter(IDropTarget *self, IDataObject *data, DWORD keys, POINTL pt, DWORD *effect) {
    (void)self; (void)pt;
    FORMATETC f = { CF_HDROP, NULL, DVASPECT_CONTENT, -1, TYMED_HGLOBAL };
    *effect = IDataObject_QueryGetData(data, &f) == S_OK ? cursor_effect(keys, *effect) : DROPEFFECT_NONE;
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE over(IDropTarget *self, DWORD keys, POINTL pt, DWORD *effect) {
    (void)self; (void)pt;
    *effect = cursor_effect(keys, *effect);
    return S_OK;
}
static HRESULT STDMETHODCALLTYPE leave(IDropTarget *self) { (void)self; return S_OK; }
static HRESULT STDMETHODCALLTYPE dropped(IDropTarget *self, IDataObject *data, DWORD keys, POINTL pt, DWORD *effect) {
    (void)self;
    POINT p = { pt.x, pt.y };
    ScreenToClient(drop_window, &p);
    UINT dpi = GetDpiForWindow(drop_window);
    if (dpi < 48) dpi = 96;
    keep_drop(data);
    drop_x = (float)p.x * 96.0f / (float)dpi;
    drop_y = (float)p.y * 96.0f / (float)dpi;
    drop_keys = keys;
    drop_ready = drop_len > 0;
    // The app does the move or copy itself. Reporting NONE stops the source from deleting the
    // originals on top of that.
    *effect = DROPEFFECT_NONE;
    return S_OK;
}
static IDropTargetVtbl vtable = { query, add_ref, release, enter, over, leave, dropped };
static IDropTarget target = { &vtable };

// Windows drops the glass while the window is inactive. Being told "glass" again when it comes
// back does nothing, so it is switched off and on.
#define REGLASS (WM_APP + 57)
static int glass_on;
void blood_bf_glass(uint32_t on) { glass_on = on != 0; }

// Where the mouse was last and whether its left button is held, in client points. The window
// library repeats an old position after redrawing, so drags read this instead.
static float mouse_x;
static int mouse_down;
float blood_bf_mouse_x(void) { return mouse_x; }
uint32_t blood_bf_mouse_down(void) { return (uint32_t)mouse_down; }

#define QUICK_KEY 71
static int quick_asked, quick_global = 1, quick_held;
static HWND quick_window;
uint32_t blood_bf_quick_take(void) { uint32_t r = (uint32_t)quick_asked; quick_asked = 0; return r; }
static void quick_apply(void) {
    if (!quick_window) return;
    if (quick_global && !quick_held) quick_held = RegisterHotKey(quick_window, QUICK_KEY, MOD_ALT | MOD_NOREPEAT, VK_SPACE) != 0;
    else if (!quick_global && quick_held) { UnregisterHotKey(quick_window, QUICK_KEY); quick_held = 0; }
}
void blood_bf_quick_hotkey(uint32_t on) { quick_global = on != 0; quick_apply(); }

static int place_file(wchar_t *path) {
    wchar_t data[MAX_PATH];
    DWORD n = GetEnvironmentVariableW(L"APPDATA", data, MAX_PATH);
    if (!n || n >= MAX_PATH) return 0;
    _snwprintf(path, MAX_PATH - 1, L"%ls\\Bloodyfiles", data);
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

static void step_history(HWND h, WPARAM arrow) {
    BYTE keys[256], held[256];
    if (!GetKeyboardState(keys)) return;
    memcpy(held, keys, sizeof held);
    held[VK_MENU] |= 0x80;
    SetKeyboardState(held);
    SendMessageW(h, WM_SYSKEYDOWN, arrow, 1 | (1 << 29));
    SetKeyboardState(keys);
    SendMessageW(h, WM_SYSKEYUP, arrow, 1 | (1 << 29) | (3u << 30));
}

static LRESULT CALLBACK glass_watch(HWND h, UINT m, WPARAM wp, LPARAM lp, UINT_PTR id, DWORD_PTR data) {
    (void)id; (void)data;
    if (m == WM_GETMINMAXINFO) {
        LRESULT r = DefSubclassProc(h, m, wp, lp);
        UINT scale = GetDpiForWindow(h);
        if (!scale) scale = 96;
        MINMAXINFO *limits = (MINMAXINFO *)lp;
        limits->ptMinTrackSize.x = MulDiv(860, scale, 96);
        limits->ptMinTrackSize.y = MulDiv(560, scale, 96);
        return r;
    }
    if (m == WM_MOUSEMOVE || m == WM_LBUTTONDOWN || m == WM_LBUTTONUP) {
        UINT dpi = GetDpiForWindow(h);
        mouse_x = (float)(short)LOWORD(lp) * 96.0f / (float)(dpi < 48 ? 96 : dpi);
        if (m == WM_LBUTTONDOWN) mouse_down = 1;
        if (m == WM_LBUTTONUP) mouse_down = 0;
    }
    if (m == WM_CAPTURECHANGED) mouse_down = 0;
    if (m == WM_EXITSIZEMOVE || m == WM_CLOSE) place_save(h);
    // The side buttons, and keyboards with Back and Forward keys, press Alt+Left and Alt+Right.
    if (m == WM_XBUTTONDOWN || m == WM_XBUTTONDBLCLK) return TRUE;
    if (m == WM_XBUTTONUP) { step_history(h, GET_XBUTTON_WPARAM(wp) == XBUTTON1 ? VK_LEFT : VK_RIGHT); return TRUE; }
    if (m == WM_APPCOMMAND) {
        int command = GET_APPCOMMAND_LPARAM(lp);
        if (command == APPCOMMAND_BROWSER_BACKWARD || command == APPCOMMAND_BROWSER_FORWARD) {
            step_history(h, command == APPCOMMAND_BROWSER_BACKWARD ? VK_LEFT : VK_RIGHT);
            return TRUE;
        }
    }
    if (m == WM_HOTKEY && wp == QUICK_KEY) {
        quick_asked = 1;
        if (IsIconic(h)) ShowWindow(h, SW_RESTORE);
        SetForegroundWindow(h);
        return 0;
    }
    if (m == WM_SYSKEYDOWN && wp == VK_SPACE) { quick_asked = 1; return 0; }
    if (m == WM_SYSCOMMAND && (wp & 0xFFF0) == SC_KEYMENU && lp == VK_SPACE) return 0;
    // Posted, so that it runs after the window library has had its say.
    if ((m == WM_ACTIVATE && LOWORD(wp) != WA_INACTIVE) || (m == WM_NCACTIVATE && wp)) PostMessageW(h, REGLASS, 0, 0);
    if (m == REGLASS && glass_on) {
        int none = 1, acrylic = 3;
        DwmSetWindowAttribute(h, 38, &none, sizeof none);
        DwmSetWindowAttribute(h, 38, &acrylic, sizeof acrylic);
        return 0;
    }
    return DefSubclassProc(h, m, wp, lp);
}

void blood_bf_drop_register(uint64_t host) {
    HWND hwnd = (HWND)blood_win_hwnd_for_host(host);
    if (!hwnd || hwnd == drop_window) return;
    SetWindowSubclass(hwnd, glass_watch, 7, 0);
    place_restore(hwnd);
    quick_window = hwnd;
    quick_apply();
    HICON big = LoadImageW(GetModuleHandleW(NULL), MAKEINTRESOURCEW(1), IMAGE_ICON, 32, 32, 0);
    HICON little = LoadImageW(GetModuleHandleW(NULL), MAKEINTRESOURCEW(1), IMAGE_ICON, 16, 16, 0);
    if (big) SendMessageW(hwnd, WM_SETICON, ICON_BIG, (LPARAM)big);
    if (little) SendMessageW(hwnd, WM_SETICON, ICON_SMALL, (LPARAM)little);
    OleInitialize(NULL);
    if (SUCCEEDED(RegisterDragDrop(hwnd, &target))) drop_window = hwnd;
}

uint32_t blood_bf_drop_take(void) { uint32_t r = drop_ready; drop_ready = 0; return r; }
uint32_t blood_bf_drop_len(void) { return drop_len; }
uint32_t blood_bf_drop_byte(uint32_t i) { return i < drop_len ? (uint8_t)drop_paths[i] : 0; }
float blood_bf_drop_x(void) { return drop_x; }
float blood_bf_drop_y(void) { return drop_y; }
uint32_t blood_bf_drop_keys(void) { return ((drop_keys & MK_CONTROL) ? 1u : 0u) | ((drop_keys & MK_SHIFT) ? 2u : 0u); }

uint32_t blood_bf_client_size(void) {
    RECT rc;
    if (!drop_window || !GetClientRect(drop_window, &rc)) return 0;
    UINT dpi = GetDpiForWindow(drop_window);
    if (dpi < 48) dpi = 96;
    return (uint32_t)(rc.right * 96 / (int)dpi) | ((uint32_t)(rc.bottom * 96 / (int)dpi) << 16);
}

void blood_bf_drag(const uint8_t *paths, size_t len) {
    wchar_t *w = wide(paths, len);
    if (!w) return;
    PIDLIST_ABSOLUTE ids[512];
    UINT n = 0;
    wchar_t *at = w;
    while (*at && n < 512) {
        wchar_t *end = wcschr(at, L'\n');
        if (end) *end = 0;
        ids[n] = ILCreateFromPathW(at);
        if (ids[n]) n++;
        if (!end) break;
        at = end + 1;
    }
    IShellItemArray *items = NULL;
    IDataObject *data = NULL;
    if (n && SUCCEEDED(SHCreateShellItemArrayFromIDLists(n, (PCIDLIST_ABSOLUTE_ARRAY)ids, &items)) &&
        SUCCEEDED(IShellItemArray_BindToHandler(items, NULL, &BHID_DataObject, &IID_IDataObject, (void **)&data))) {
        DWORD effect = 0;
        SHDoDragDrop(NULL, data, NULL, DROPEFFECT_COPY | DROPEFFECT_MOVE | DROPEFFECT_LINK, &effect);
        if (drop_window) PostMessageW(drop_window, WM_LBUTTONUP, 0, 0);
    }
    if (data) IDataObject_Release(data);
    if (items) IShellItemArray_Release(items);
    for (UINT i = 0; i < n; i++) ILFree(ids[i]);
    free(w);
}

static IContextMenu2 *menu2;

uint32_t blood_bf_tint(uint32_t rgb);
static COLORREF themed(uint32_t c) { c = blood_bf_tint(c); return RGB(c >> 16 & 255, c >> 8 & 255, c & 255); }
#define RGBX(c) themed(c)
typedef struct Line { struct Line *next; ULONG_PTR data; HBITMAP bitmap; HMENU menu; UINT at; int separator, submenu; wchar_t text[260]; } Line;
static Line *menu_lines;
static HFONT menu_font;
static HBRUSH menu_back;
static int menu_dpi = 96;
#define DP(v) MulDiv((v), menu_dpi, 96)

static Line *our_line(ULONG_PTR data) {
    for (Line *l = menu_lines; l; l = l->next) if ((ULONG_PTR)l == data) return l;
    return NULL;
}

static void take_over(HMENU menu) {
    MENUINFO info = { sizeof info };
    info.fMask = MIM_BACKGROUND;
    info.hbrBack = menu_back;
    SetMenuInfo(menu, &info);
    int n = GetMenuItemCount(menu);
    for (int i = 0; i < n; i++) {
        MENUITEMINFOW it = { sizeof it };
        it.fMask = MIIM_FTYPE | MIIM_DATA | MIIM_BITMAP | MIIM_SUBMENU;
        if (!GetMenuItemInfoW(menu, i, TRUE, &it) || (it.fType & MFT_OWNERDRAW)) continue;
        Line *l = calloc(1, sizeof *l);
        if (!l) return;
        l->data = it.dwItemData;
        l->bitmap = it.hbmpItem;
        l->menu = menu;
        l->at = (UINT)i;
        l->separator = (it.fType & MFT_SEPARATOR) != 0;
        l->submenu = it.hSubMenu != NULL;
        GetMenuStringW(menu, i, l->text, 260, MF_BYPOSITION);
        l->next = menu_lines;
        menu_lines = l;
        // Without the bitmap: in a submenu, a line that keeps one is sized by it alone and comes out
        // as a sliver. draw_line draws it.
        it.fMask = MIIM_FTYPE | MIIM_DATA | MIIM_BITMAP;
        it.hbmpItem = NULL;
        it.fType |= MFT_OWNERDRAW;
        it.dwItemData = (ULONG_PTR)l;
        SetMenuItemInfoW(menu, i, TRUE, &it);
    }
}

// The shell's commands find what they are about by the data it put on their lines, so that goes
// back while it fills a submenu (`ours` 0, then 1 again) and before a command is carried out.
static void lend_data(int ours, int submenus_only) {
    for (Line *l = menu_lines; l; l = l->next) {
        if (submenus_only && !l->submenu) continue;
        MENUITEMINFOW it = { sizeof it };
        it.fMask = MIIM_DATA;
        if (!GetMenuItemInfoW(l->menu, l->at, TRUE, &it)) continue;
        if (it.dwItemData != (ours ? l->data : (ULONG_PTR)l)) continue;
        it.dwItemData = ours ? (ULONG_PTR)l : l->data;
        SetMenuItemInfoW(l->menu, l->at, TRUE, &it);
    }
}

static void measure_line(HWND h, MEASUREITEMSTRUCT *m, const Line *l) {
    if (l->separator) { m->itemWidth = DP(40); m->itemHeight = DP(9); return; }
    HDC dc = GetDC(h);
    HGDIOBJ old = SelectObject(dc, menu_font);
    RECT r = { 0 };
    DrawTextW(dc, l->text, -1, &r, DT_SINGLELINE | DT_CALCRECT | DT_EXPANDTABS);
    SelectObject(dc, old);
    ReleaseDC(h, dc);
    m->itemWidth = r.right + DP(70);
    m->itemHeight = DP(30);
}

static void draw_line(DRAWITEMSTRUCT *d, const Line *l) {
    HDC dc = d->hDC;
    RECT r = d->rcItem;
    FillRect(dc, &r, menu_back);
    if (l->separator) {
        RECT rule = { r.left + DP(8), (r.top + r.bottom) / 2, r.right - DP(8), (r.top + r.bottom) / 2 + 1 };
        HBRUSH b = CreateSolidBrush(RGBX(0x3F393A));
        FillRect(dc, &rule, b);
        DeleteObject(b);
        return;
    }
    int dead = (d->itemState & (ODS_GRAYED | ODS_DISABLED)) != 0;
    if ((d->itemState & ODS_SELECTED) && !dead) {
        HBRUSH b = CreateSolidBrush(RGBX(0x403537));
        HGDIOBJ old = SelectObject(dc, b), pen = SelectObject(dc, GetStockObject(NULL_PEN));
        RoundRect(dc, r.left + DP(4), r.top, r.right - DP(4), r.bottom, DP(10), DP(10));
        SelectObject(dc, old);
        SelectObject(dc, pen);
        DeleteObject(b);
    }
    int size = DP(16), x = r.left + DP(12), y = (r.top + r.bottom - size) / 2;
    if (l->bitmap == HBMMENU_CALLBACK && menu2) {
        DRAWITEMSTRUCT ask = *d;
        ask.itemData = l->data;
        SetRect(&ask.rcItem, x, y, x + size, y + size);
        IContextMenu2_HandleMenuMsg(menu2, WM_DRAWITEM, 0, (LPARAM)&ask);
    } else if ((ULONG_PTR)l->bitmap > 16) {
        BITMAP bm;
        if (GetObjectW(l->bitmap, sizeof bm, &bm)) {
            HDC src = CreateCompatibleDC(dc);
            HGDIOBJ old = SelectObject(src, l->bitmap);
            BLENDFUNCTION f = { AC_SRC_OVER, 0, 255, bm.bmBitsPixel == 32 ? AC_SRC_ALPHA : 0 };
            GdiAlphaBlend(dc, x, y, size, size, src, 0, 0, bm.bmWidth, bm.bmHeight, f);
            SelectObject(src, old);
            DeleteDC(src);
        }
    }
    HGDIOBJ old = SelectObject(dc, menu_font);
    SetBkMode(dc, TRANSPARENT);
    SetTextColor(dc, dead ? RGBX(0x625C5D) : RGBX(0xF3F1F1));
    RECT words = { r.left + DP(40), r.top, r.right - DP(24), r.bottom };
    UINT flags = DT_SINGLELINE | DT_VCENTER | DT_EXPANDTABS | ((d->itemState & ODS_NOACCEL) ? DT_HIDEPREFIX : 0);
    DrawTextW(dc, l->text, -1, &words, flags);
    if (l->submenu) {
        HPEN pen = CreatePen(PS_SOLID, DP(1) ? DP(1) : 1, RGBX(0xC4BEBF));
        HGDIOBJ was = SelectObject(dc, pen);
        int cx = r.right - DP(16), cy = (r.top + r.bottom) / 2;
        MoveToEx(dc, cx - DP(2), cy - DP(4), NULL);
        LineTo(dc, cx + DP(2), cy);
        LineTo(dc, cx - DP(3), cy + DP(5));
        SelectObject(dc, was);
        DeleteObject(pen);
    }
    SelectObject(dc, old);
    if (l->submenu) ExcludeClipRect(dc, r.left, r.top, r.right, r.bottom);
}

#define ASK_SHOW (WM_APP + 1)
#define ASK_WARM (WM_APP + 2)
#define ASK_PREPARE (WM_APP + 3)
static void asked(UINT m, LPARAM lp);

// Windows waits close to half a second before it opens a submenu under the pointer (a setting for
// every program, which is not ours to change). Its own menus are told to open sooner.
#define SUB_TIMER 1
#define SUB_WAIT 60
static void open_sub_now(void) {
    POINT p;
    GetCursorPos(&p);
    HWND under = WindowFromPoint(p);
    wchar_t cls[16];
    if (under && GetClassNameW(under, cls, 16) && !wcscmp(cls, L"#32768"))
        PostMessageW(under, WM_TIMER, 0xFFFE, 0);
}

static LRESULT CALLBACK menu_proc(HWND h, UINT m, WPARAM wp, LPARAM lp) {
    if (m == ASK_SHOW || m == ASK_WARM || m == ASK_PREPARE) { asked(m, lp); return 0; }
    if (m == WM_MENUSELECT) {
        if ((HIWORD(wp) & MF_POPUP) && HIWORD(wp) != 0xFFFF) SetTimer(h, SUB_TIMER, SUB_WAIT, NULL);
        else KillTimer(h, SUB_TIMER);
    }
    if (m == WM_TIMER && wp == SUB_TIMER) { KillTimer(h, SUB_TIMER); open_sub_now(); return 0; }
    if (m == WM_ENTERIDLE && wp == MSGF_MENU && lp) {
        DWORD round = 2;
        COLORREF edge = RGBX(0x3F393A);
        DwmSetWindowAttribute((HWND)lp, 33, &round, sizeof round);
        DwmSetWindowAttribute((HWND)lp, 34, &edge, sizeof edge);
    }
    if (m == WM_MEASUREITEM) {
        MEASUREITEMSTRUCT *it = (MEASUREITEMSTRUCT *)lp;
        Line *l = it->CtlType == ODT_MENU ? our_line(it->itemData) : NULL;
        if (l) { measure_line(h, it, l); return TRUE; }
    }
    if (m == WM_DRAWITEM) {
        DRAWITEMSTRUCT *it = (DRAWITEMSTRUCT *)lp;
        Line *l = it->CtlType == ODT_MENU ? our_line(it->itemData) : NULL;
        if (l) { draw_line(it, l); return TRUE; }
    }
    if (menu2 && (m == WM_INITMENUPOPUP || m == WM_DRAWITEM || m == WM_MEASUREITEM)) {
        if (m == WM_INITMENUPOPUP) lend_data(0, 1);
        IContextMenu2_HandleMenuMsg(menu2, m, wp, lp);
        if (m == WM_INITMENUPOPUP) { lend_data(1, 1); take_over((HMENU)wp); }
        return 0;
    }
    if (m == WM_INITMENUPOPUP) take_over((HMENU)wp);
    return DefWindowProcW(h, m, wp, lp);
}

// One thread owns the menu and stays for the life of the program. The shell's extensions are then
// loaded once, not at every click, and the windows a command opens (Properties, Send to, WinRAR)
// have a thread that goes on answering them.

typedef struct { wchar_t *path; const char *verb; } MenuJob;

static HWND menu_owner;
static DWORD menu_thread_id;
static HANDLE menu_ready;
static volatile LONG menu_done, menu_picked;
static int menu_busy;
static IContextMenu *kept[4];

typedef struct { wchar_t *path; IContextMenu *cm; HMENU menu; } Built;
static Built ready;

static Built build_menu(const wchar_t *path) {
    Built b = { 0 };
    PIDLIST_ABSOLUTE id = ILCreateFromPathW(path);
    IShellFolder *folder = NULL;
    PCUITEMID_CHILD child = NULL;
    b.menu = CreatePopupMenu();
    if (id && b.menu &&
        SUCCEEDED(SHBindToParent(id, &IID_IShellFolder, (void **)&folder, &child)) &&
        SUCCEEDED(IShellFolder_GetUIObjectOf(folder, menu_owner, 1, &child, &IID_IContextMenu, NULL, (void **)&b.cm)) &&
        SUCCEEDED(IContextMenu_QueryContextMenu(b.cm, b.menu, 0, 1, 0x7FFF, CMF_NORMAL | CMF_CANRENAME)))
        b.path = _wcsdup(path);
    if (folder) IShellFolder_Release(folder);
    if (id) ILFree(id);
    return b;
}

static void drop_built(Built *b) {
    if (b->cm) IContextMenu_Release(b->cm);
    if (b->menu) DestroyMenu(b->menu);
    free(b->path);
    memset(b, 0, sizeof *b);
}

static void show_menu(MenuJob *job) {
    const wchar_t *path = job->path;
    Built b = { 0 };
    if (ready.path && !job->verb && !_wcsicmp(ready.path, path)) { b = ready; memset(&ready, 0, sizeof ready); }
    else { drop_built(&ready); b = build_menu(path); }
    IContextMenu *cm = b.cm;
    HMENU menu = b.menu;
    POINT p;
    GetCursorPos(&p);
    if (b.path) {
        IContextMenu_QueryInterface(cm, &IID_IContextMenu2, (void **)&menu2);
        ShowWindow(menu_owner, SW_SHOW);
        SetForegroundWindow(menu_owner);
        int cmd = 0;
        if (!job->verb) {
            SetWindowPos(menu_owner, NULL, p.x, p.y, 0, 0, SWP_NOZORDER);
            menu_dpi = (int)GetDpiForWindow(menu_owner);
            menu_back = CreateSolidBrush(RGBX(0x2B2627));
            menu_font = CreateFontW(-DP(13), 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET, 0, 0, CLEARTYPE_QUALITY, 0, L"Segoe UI");
            take_over(menu);
            cmd = TrackPopupMenuEx(menu, TPM_RETURNCMD | TPM_RIGHTBUTTON | TPM_NOANIMATION, p.x, p.y, menu_owner, NULL);
            KillTimer(menu_owner, SUB_TIMER);
            lend_data(0, 0);
        }
        wchar_t verb[64] = L"";
        if (cmd > 0 && FAILED(IContextMenu_GetCommandString(cm, (UINT_PTR)(cmd - 1), GCS_VERBW, NULL, (LPSTR)verb, 64))) verb[0] = 0;
        if (!_wcsicmp(verb, L"rename")) InterlockedExchange(&menu_picked, 1);
        else if (!_wcsicmp(verb, L"open") && PathIsDirectoryW(path)) InterlockedExchange(&menu_picked, 2);
        else if (!_wcsicmp(verb, L"pintohome")) InterlockedExchange(&menu_picked, 3);
        else if (!_wcsicmp(verb, L"unpinfromhome")) InterlockedExchange(&menu_picked, 4);
        else if (job->verb || cmd > 0) {
            wchar_t *dir = _wcsdup(path);
            char dir_a[MAX_PATH] = "";
            if (dir) {
                PathRemoveFileSpecW(dir);
                WideCharToMultiByte(CP_ACP, 0, dir, -1, dir_a, sizeof dir_a, NULL, NULL);
            }
            CMINVOKECOMMANDINFOEX run = { sizeof run };
            run.fMask = CMIC_MASK_UNICODE | CMIC_MASK_PTINVOKE;
            run.hwnd = menu_owner;
            run.lpVerb = job->verb ? job->verb : MAKEINTRESOURCEA(cmd - 1);
            run.lpVerbW = job->verb ? L"Windows.ModernShare" : MAKEINTRESOURCEW(cmd - 1);
            run.lpDirectory = dir_a;
            run.lpDirectoryW = dir;
            run.nShow = SW_SHOWNORMAL;
            run.ptInvoke = p;
            IContextMenu_InvokeCommand(cm, (CMINVOKECOMMANDINFO *)&run);
            free(dir);
            if (kept[3]) IContextMenu_Release(kept[3]);
            memmove(kept + 1, kept, 3 * sizeof *kept);
            kept[0] = cm;
            IContextMenu_AddRef(cm);
        }
        InterlockedExchange(&menu_done, 1);
    }
    if (menu2) { IContextMenu2_Release(menu2); menu2 = NULL; }
    drop_built(&b);
    while (menu_lines) { Line *next = menu_lines->next; free(menu_lines); menu_lines = next; }
    if (menu_font) { DeleteObject(menu_font); menu_font = NULL; }
    if (menu_back) { DeleteObject(menu_back); menu_back = NULL; }
}

static void warm_menu(void) {
    wchar_t home[MAX_PATH];
    if (!GetEnvironmentVariableW(L"USERPROFILE", home, MAX_PATH)) return;
    PIDLIST_ABSOLUTE id = ILCreateFromPathW(home);
    IShellFolder *folder = NULL;
    PCUITEMID_CHILD child = NULL;
    IContextMenu *cm = NULL;
    HMENU menu = CreatePopupMenu();
    if (id && menu && SUCCEEDED(SHBindToParent(id, &IID_IShellFolder, (void **)&folder, &child)) &&
        SUCCEEDED(IShellFolder_GetUIObjectOf(folder, menu_owner, 1, &child, &IID_IContextMenu, NULL, (void **)&cm)) &&
        SUCCEEDED(IContextMenu_QueryContextMenu(cm, menu, 0, 1, 0x7FFF, CMF_NORMAL))) {
        IContextMenu2 *fill = NULL;
        if (SUCCEEDED(IContextMenu_QueryInterface(cm, &IID_IContextMenu2, (void **)&fill))) {
            for (int i = 0; i < GetMenuItemCount(menu); i++) {
                HMENU sub = GetSubMenu(menu, i);
                if (sub) IContextMenu2_HandleMenuMsg(fill, WM_INITMENUPOPUP, (WPARAM)sub, i);
            }
            IContextMenu2_Release(fill);
        }
    }
    if (cm) IContextMenu_Release(cm);
    if (folder) IShellFolder_Release(folder);
    if (menu) DestroyMenu(menu);
    if (id) ILFree(id);
}

static void asked(UINT m, LPARAM lp) {
    static int preparing;
    static MenuJob *waiting;
    MenuJob *job = (MenuJob *)lp;
    if (preparing && m == ASK_SHOW) {
        if (waiting) { free(waiting->path); free(waiting); }
        waiting = job;
        return;
    }
    if (!menu_busy) {
        menu_busy = 1;
        if (m == ASK_WARM) warm_menu();
        else if (m == ASK_PREPARE) {
            preparing = 1;
            drop_built(&ready);
            ready = build_menu(job->path);
            preparing = 0;
        } else show_menu(job);
        menu_busy = 0;
    }
    if (job) { free(job->path); free(job); }
    if (!preparing && !menu_busy && waiting) {
        MenuJob *next = waiting;
        waiting = NULL;
        asked(ASK_SHOW, (LPARAM)next);
    }
}

static DWORD WINAPI menu_thread(void *arg) {
    (void)arg;
    OleInitialize(NULL);
    WNDCLASSW wc = { 0 };
    wc.lpfnWndProc = menu_proc;
    wc.hInstance = GetModuleHandleW(NULL);
    wc.lpszClassName = L"BloodyfilesMenu";
    RegisterClassW(&wc);
    menu_owner = CreateWindowExW(WS_EX_TOOLWINDOW, wc.lpszClassName, L"", WS_POPUP, 0, 0, 0, 0, NULL, NULL, wc.hInstance, NULL);
    // Dark borders and scroll arrows: uxtheme's "force dark", which has no public name.
    HMODULE ux = LoadLibraryExW(L"uxtheme.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    int (WINAPI *dark)(int) = ux ? (int (WINAPI *)(int))(void *)GetProcAddress(ux, MAKEINTRESOURCEA(135)) : NULL;
    if (dark) dark(2);
    MSG msg;
    SetEvent(menu_ready);
    while (GetMessageW(&msg, NULL, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }
    return 0;
}

static int menu_start(void) {
    if (menu_thread_id) return 1;
    menu_ready = CreateEventW(NULL, TRUE, FALSE, NULL);
    HANDLE t = menu_ready ? CreateThread(NULL, 0, menu_thread, NULL, 0, &menu_thread_id) : NULL;
    if (!t) { menu_thread_id = 0; return 0; }
    CloseHandle(t);
    WaitForSingleObject(menu_ready, 2000);
    return 1;
}

static void start_menu(const uint8_t *path, size_t len, const char *verb) {
    MenuJob *job = calloc(1, sizeof *job);
    if (!job) return;
    job->path = wide(path, len);
    job->verb = verb;
    if (!job->path || !menu_start() || !PostMessageW(menu_owner, ASK_SHOW, 0, (LPARAM)job)) { free(job->path); free(job); }
}
void blood_bf_shell_menu(const uint8_t *path, size_t len) { start_menu(path, len, NULL); }
void blood_bf_shell_prepare(const uint8_t *path, size_t len) {
    MenuJob *job = calloc(1, sizeof *job);
    if (!job) return;
    job->path = wide(path, len);
    if (!job->path || !menu_start() || !PostMessageW(menu_owner, ASK_PREPARE, 0, (LPARAM)job)) { free(job->path); free(job); }
}
void blood_bf_share(const uint8_t *path, size_t len) { start_menu(path, len, "Windows.ModernShare"); }
void blood_bf_shell_warm(void) { if (menu_start()) PostMessageW(menu_owner, ASK_WARM, 0, 0); }
uint32_t blood_bf_menu_picked(void) { return (uint32_t)InterlockedExchange(&menu_picked, 0); }

static UINT drop_effect_format(void) { return RegisterClipboardFormatW(CFSTR_PREFERREDDROPEFFECT); }

void blood_bf_clip_files(const uint8_t *paths, size_t len, uint32_t cut) {
    wchar_t *w = wide(paths, len);
    if (!w) return;
    size_t n = wcslen(w);
    HGLOBAL mem = GlobalAlloc(GHND, sizeof(DROPFILES) + (n + 2) * sizeof(wchar_t));
    HGLOBAL effect = GlobalAlloc(GHND, sizeof(DWORD));
    if (mem && effect && OpenClipboard(drop_window)) {
        DROPFILES *d = GlobalLock(mem);
        d->pFiles = sizeof *d;
        d->fWide = TRUE;
        wchar_t *out = (wchar_t *)(d + 1);
        for (size_t i = 0; i < n; i++) out[i] = w[i] == L'\n' ? 0 : w[i];
        GlobalUnlock(mem);
        DWORD *e = GlobalLock(effect);
        *e = cut ? DROPEFFECT_MOVE : DROPEFFECT_COPY;
        GlobalUnlock(effect);
        EmptyClipboard();
        if (SetClipboardData(CF_HDROP, mem)) mem = NULL;
        if (SetClipboardData(drop_effect_format(), effect)) effect = NULL;
        CloseClipboard();
    }
    if (mem) GlobalFree(mem);
    if (effect) GlobalFree(effect);
    free(w);
}

uint32_t blood_bf_clip_has(void) { return IsClipboardFormatAvailable(CF_HDROP) != 0; }

uint32_t blood_bf_clip_take(void) {
    uint32_t kind = 0;
    if (!OpenClipboard(drop_window)) return 0;
    HDROP drop = (HDROP)GetClipboardData(CF_HDROP);
    if (drop) {
        UINT count = DragQueryFileW(drop, 0xFFFFFFFF, NULL, 0);
        size_t cap = 0x100000, used = 0;
        char *out = malloc(cap);
        wchar_t one[4096];
        for (UINT i = 0; out && i < count; i++) {
            if (!DragQueryFileW(drop, i, one, 4096)) continue;
            int n = WideCharToMultiByte(CP_UTF8, 0, one, -1, out + used + (used ? 1 : 0), (int)(cap - used - 1), NULL, NULL);
            if (n <= 1) break;
            if (used) out[used++] = '\n';
            used += (size_t)n - 1;
        }
        free(drop_paths);
        drop_paths = out;
        drop_len = (uint32_t)used;
        kind = used ? 1 : 0;
        HANDLE h = GetClipboardData(drop_effect_format());
        DWORD *e = h ? GlobalLock(h) : NULL;
        if (kind && e && (*e & DROPEFFECT_MOVE) && !(*e & DROPEFFECT_COPY)) kind = 2;
        if (e) GlobalUnlock(h);
    }
    CloseClipboard();
    return kind;
}
void blood_bf_clip_clear(void) { if (OpenClipboard(drop_window)) { EmptyClipboard(); CloseClipboard(); } }

// PowerShell by its full path, started in `dir`: no arguments, so a folder name is never a command,
// and no search that could pick up a program lying in that folder.
int32_t blood_bf_terminal(const uint8_t *dir, size_t len) {
    wchar_t *w = wide(dir, len);
    if (!w) return 1;
    wchar_t exe[MAX_PATH];
    UINT n = GetSystemDirectoryW(exe, MAX_PATH);
    int32_t bad = 1;
    if (n > 0 && n < MAX_PATH - 48) {
        wcscat(exe, L"\\WindowsPowerShell\\v1.0\\powershell.exe");
        bad = (INT_PTR)ShellExecuteW(NULL, NULL, exe, NULL, w, SW_SHOWNORMAL) <= 32;
    }
    free(w);
    return bad;
}

uint32_t blood_bf_menu_done(void) { return (uint32_t)InterlockedExchange(&menu_done, 0); }

void blood_bf_properties(const uint8_t *path, size_t len) {
    wchar_t *w = wide(path, len);
    if (w) SHObjectProperties(drop_window, SHOP_FILEPATH, w, NULL);
    free(w);
}

void blood_bf_clip_text(const uint8_t *text, size_t len) {
    wchar_t *w = wide(text, len);
    if (!w) return;
    size_t bytes = (wcslen(w) + 1) * sizeof *w;
    HGLOBAL mem = GlobalAlloc(GMEM_MOVEABLE, bytes);
    if (mem && OpenClipboard(drop_window)) {
        memcpy(GlobalLock(mem), w, bytes);
        GlobalUnlock(mem);
        EmptyClipboard();
        if (SetClipboardData(CF_UNICODETEXT, mem)) mem = NULL;
        CloseClipboard();
    }
    if (mem) GlobalFree(mem);
    free(w);
}
