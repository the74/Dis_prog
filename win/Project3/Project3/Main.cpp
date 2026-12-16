// Метод Гомори (целочисленное линейное программирование) — SDL3 + SDL3_ttf. Windows / Linux / macOS / Android.
// Задача: F = C*x -> max,  A*x = B,  x >= 0, x — целые. Начальный базис — единичные столбцы в A.
// Файл в кодировке UTF-8 (в CMake для MSVC флаг /utf-8 уже включён).

#include <SDL3/SDL.h>
#include <SDL3/SDL_main.h>
#include <SDL3_ttf/SDL_ttf.h>

#include <algorithm>
#include <climits>
#include <cstdint>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
typedef long long ll;

static_assert(sizeof("я") == 3, "Файл должен компилироваться как UTF-8: добавьте параметр компилятора /utf-8");

// ====================================================================
static ll absll(ll x) { return x < 0 ? -x : x; }
static ll gcdll(ll a, ll b) {
    a = absll(a); b = absll(b);
    while (b) { ll t = a % b; a = b; b = t; }
    return a;
}
static ll mulc(ll a, ll b) {
    if (a == 0 || b == 0) return 0;
    if (absll(a) > LLONG_MAX / absll(b)) throw runtime_error("переполнение при вычислениях в дробях (числа слишком большие)");
    return a * b;
}
static ll addc(ll a, ll b) {
    if ((b > 0 && a > LLONG_MAX - b) || (b < 0 && a < LLONG_MIN - b))
        throw runtime_error("переполнение при вычислениях в дробях (числа слишком большие)");
    return a + b;
}

struct Fr {
    ll n, d;
    Fr() : n(0), d(1) {}
    Fr(ll a) : n(a), d(1) {}
    static Fr make(ll a, ll b) {
        if (b == 0) throw runtime_error("деление на ноль");
        if (b < 0) { a = -a; b = -b; }
        ll g = gcdll(a, b);
        if (g > 1) { a /= g; b /= g; }
        Fr r; r.n = a; r.d = b;
        return r;
    }
    bool isZero() const { return n == 0; }
    bool isInt() const { return d == 1; }
};
static Fr operator-(const Fr& a) { Fr r; r.n = -a.n; r.d = a.d; return r; }
static Fr operator+(const Fr& a, const Fr& b) {
    ll g = gcdll(a.d, b.d);
    ll ad = b.d / g, bd = a.d / g;
    return Fr::make(addc(mulc(a.n, ad), mulc(b.n, bd)), mulc(a.d, ad));
}
static Fr operator-(const Fr& a, const Fr& b) { return a + (-b); }
static Fr operator*(const Fr& a, const Fr& b) {
    ll g1 = gcdll(a.n, b.d), g2 = gcdll(b.n, a.d);
    if (g1 == 0) g1 = 1;
    if (g2 == 0) g2 = 1;
    return Fr::make(mulc(a.n / g1, b.n / g2), mulc(a.d / g2, b.d / g1));
}
static Fr operator/(const Fr& a, const Fr& b) {
    if (b.n == 0) throw runtime_error("деление на ноль");
    return a * Fr::make(b.d, b.n);
}
static bool operator<(const Fr& a, const Fr& b) { return mulc(a.n, b.d) < mulc(b.n, a.d); }
static bool operator>(const Fr& a, const Fr& b) { return b < a; }

static ll floorFr(const Fr& a) {
    ll q = a.n / a.d;
    if (a.n % a.d != 0 && a.n < 0) q--;
    return q;
}
static Fr fracPart(const Fr& a) { return a - Fr(floorFr(a)); }
static string str(const Fr& a) {
    if (a.d == 1) return to_string(a.n);
    return to_string(a.n) + "/" + to_string(a.d);
}

// =====================================================================
static size_t u8prev(const string& s, size_t i) {
    if (i == 0) return 0;
    i--;
    while (i > 0 && (((unsigned char)s[i]) & 0xC0) == 0x80) i--;
    return i;
}
static size_t u8next(const string& s, size_t i) {
    if (i >= s.size()) return s.size();
    i++;
    while (i < s.size() && (((unsigned char)s[i]) & 0xC0) == 0x80) i++;
    return i;
}
static int u8len(const string& s) {
    int n = 0;
    for (unsigned char ch : s) if ((ch & 0xC0) != 0x80) n++;
    return n;
}
static size_t u8advance(const string& s, size_t i, int cols) {
    while (cols-- > 0 && i < s.size()) i = u8next(s, i);
    return i;
}

// ======================================================================= решатель
struct Solver {
    int n = 0;                 // число исходных переменных
    vector<Fr> c;              // коэффициенты целевой функции (расширяются нулями при отсечениях)
    vector<vector<Fr>> T;      // строки: [B, a1, a2, ...]
    vector<int> basis;         // индексы базисных переменных (с нуля)
    string log;

    int width() const { return (int)T[0].size(); }

    vector<Fr> delta() const {
        int w = width();
        vector<Fr> d(w);
        for (int j = 0; j < w; j++) {
            Fr s(0);
            for (size_t i = 0; i < T.size(); i++) s = s + c[basis[i]] * T[i][j];
            if (j >= 1) s = s - c[j - 1];
            d[j] = s;
        }
        return d;
    }

    void show(const string& title) {
        vector<Fr> d = delta();
        int w = width(), rows = (int)T.size();
        vector<vector<string>> cell(rows + 2, vector<string>(w + 2));
        cell[0][0] = "Базис"; cell[0][1] = "Cбаз";
        for (int j = 0; j < w; j++) cell[0][2 + j] = (j == 0) ? "B" : "A" + to_string(j);
        for (int i = 0; i < rows; i++) {
            cell[1 + i][0] = "A" + to_string(basis[i] + 1);
            cell[1 + i][1] = str(c[basis[i]]);
            for (int j = 0; j < w; j++) cell[1 + i][2 + j] = str(T[i][j]);
        }
        cell[rows + 1][0] = "Δ";
        for (int j = 0; j < w; j++) cell[rows + 1][2 + j] = str(d[j]);
        vector<int> wd(w + 2, 4);
        for (auto& r : cell)
            for (size_t k = 0; k < r.size(); k++) wd[k] = max(wd[k], u8len(r[k]));
        log += "--- " + title + "\n";
        for (size_t i = 0; i < cell.size(); i++) {
            for (size_t k = 0; k < cell[i].size(); k++) {
                int l = u8len(cell[i][k]);
                log += " " + string(wd[k] - l, ' ') + cell[i][k] + " |";
            }
            log += "\n";
            if (i == 0) log += "\n";
        }
        log += "\n";
    }

    void pivot(int r, int q) {
        Fr p = T[r][q];
        for (auto& x : T[r]) x = x / p;
        for (size_t i = 0; i < T.size(); i++) {
            if ((int)i == r) continue;
            Fr f = T[i][q];
            if (f.isZero()) continue;
            for (int j = 0; j < width(); j++) T[i][j] = T[i][j] - f * T[r][j];
        }
        basis[r] = q - 1;
    }

    // Возвращает пустую строку при успехе, иначе текст ошибки.
    string run() {
        const int MAXCUTS = 200;
        show("Исходная симплекс-таблица");

        // ---- обычный симплекс-метод (максимум: оптимально, когда все Δ >= 0)
        int it = 0;
        while (true) {
            vector<Fr> d = delta();
            int q = -1;
            for (int j = 1; j < width(); j++)
                if (d[j] < Fr(0) && (q == -1 || d[j] < d[q])) q = j;
            if (q == -1) break;
            int r = -1; Fr best;
            for (int i = 0; i < (int)T.size(); i++) {
                if (T[i][q] > Fr(0)) {
                    Fr t = T[i][0] / T[i][q];
                    if (r == -1 || t < best) { r = i; best = t; }
                }
            }
            if (r == -1) return "Целевая функция не ограничена сверху.";
            log += "Симплекс-метод: вводим A" + to_string(q) + ", выводим A" + to_string(basis[r] + 1) + "\n\n";
            pivot(r, q);
            show("Симплекс-таблица " + to_string(++it));
            if (it > 1000) return "Слишком много итераций симплекс-метода.";
        }
        log += "Оптимум без учёта целочисленности найден.\n\n";

        // ---- метод Гомори
        int cuts = 0;
        while (true) {
            int r = -1; Fr bestf;
            for (int i = 0; i < (int)T.size(); i++) {
                Fr f = fracPart(T[i][0]);
                if (!f.isZero() && (r == -1 || bestf < f)) { r = i; bestf = f; }
            }
            if (r == -1) break;                       // все базисные значения целые
            if (++cuts > MAXCUTS) return "Превышено число отсечений (200).";

            // отсечение:  -sum{a_rj} x_j + x_new = -{b_r}
            string eq;
            int oldw = width();
            vector<Fr> cutRow(oldw + 1);
            cutRow[0] = -bestf;
            for (int j = 1; j < oldw; j++) {
                Fr f = fracPart(T[r][j]);
                cutRow[j] = -f;
                if (!f.isZero()) {
                    eq += eq.empty() ? "-" : " - ";
                    eq += (f.isInt() ? "" : "(") + str(f) + (f.isInt() ? "" : ")") + "*x" + to_string(j);
                }
            }
            cutRow[oldw] = Fr(1);
            int newVar = oldw;
            log += "Отсечение " + to_string(cuts) + ": строка A" + to_string(basis[r] + 1) +
                ", дробная часть B = " + str(bestf) + "\n";
            log += "   " + eq + " + x" + to_string(newVar) + " = -" + str(bestf) + "\n\n";

            for (auto& row : T) row.push_back(Fr(0));
            c.push_back(Fr(0));
            T.push_back(cutRow);
            basis.push_back(newVar - 1);
            show("Таблица с отсечением " + to_string(cuts));

            // ---- двойственный симплекс-метод
            int guard = 0;
            while (true) {
                int rr = -1;
                for (int i = 0; i < (int)T.size(); i++)
                    if (T[i][0] < Fr(0) && (rr == -1 || T[i][0] < T[rr][0])) rr = i;
                if (rr == -1) break;
                vector<Fr> d = delta();
                int q = -1; Fr best;
                for (int j = 1; j < width(); j++) {
                    if (T[rr][j] < Fr(0)) {
                        Fr t = d[j] / (-T[rr][j]);
                        if (q == -1 || t < best) { q = j; best = t; }
                    }
                }
                if (q == -1) return "Задача не имеет целочисленного решения (система несовместна).";
                log += "Двойственный симплекс: выводим A" + to_string(basis[rr] + 1) + ", вводим A" + to_string(q) + "\n\n";
                pivot(rr, q);
                show("После двойственного симплекс-шага");
                if (++guard > 1000) return "Слишком много итераций двойственного симплекс-метода.";
            }
        }

        vector<Fr> d = delta();
        vector<Fr> x(width() - 1, Fr(0));
        for (size_t i = 0; i < T.size(); i++) x[basis[i]] = T[i][0];
        log += "=============== РЕЗУЛЬТАТ ===============\n";
        log += "F_max = " + str(d[0]) + "\n";
        log += "x* = (";
        for (int j = 0; j < n; j++) { if (j) log += "; "; log += str(x[j]); }
        log += ")\n";
        if ((int)x.size() > n) {
            log += "Дополнительные переменные (отсечения): ";
            for (int j = n; j < (int)x.size(); j++) {
                if (j > n) log += "; ";
                log += "x" + to_string(j + 1) + "=" + str(x[j]);
            }
            log += "\n";
        }
        log += "Число отсечений: " + to_string(cuts) + "\n";
        return "";
    }
};

// ======================================================================= разбор ввода
static Fr parseDec(const string& s) {
    if (s.empty()) throw runtime_error("пустое число");
    size_t i = 0; bool neg = false;
    if (s[i] == '-') { neg = true; i++; }
    else if (s[i] == '+') i++;
    ll num = 0, den = 1; bool dot = false, any = false;
    for (; i < s.size(); i++) {
        if (s[i] == '.') { if (dot) throw runtime_error("неверное число: " + s); dot = true; continue; }
        if (s[i] < '0' || s[i] > '9') throw runtime_error("неверное число: " + s);
        any = true;
        if (num > (LLONG_MAX - 9) / 10 || (dot && den > LLONG_MAX / 10)) throw runtime_error("слишком длинное число: " + s);
        num = num * 10 + (s[i] - '0');
        if (dot) den *= 10;
    }
    if (!any) throw runtime_error("неверное число: " + s);
    return Fr::make(neg ? -num : num, den);
}
static Fr parseNumber(const string& t) {
    size_t slash = t.find('/');
    if (slash != string::npos) return parseDec(t.substr(0, slash)) / parseDec(t.substr(slash + 1));
    return parseDec(t);
}
static vector<Fr> parseLine(string s) {
    for (auto& ch : s) if (ch == ',' || ch == ';' || ch == '\t' || ch == '\r') ch = ' ';
    istringstream is(s);
    vector<Fr> v; string tok;
    while (is >> tok) v.push_back(parseNumber(tok));
    return v;
}
static vector<string> splitLines(const string& s) {
    vector<string> out; string cur;
    for (char ch : s) {
        if (ch == '\r') continue;
        if (ch == '\n') { out.push_back(cur); cur.clear(); }
        else cur += ch;
    }
    out.push_back(cur);
    return out;
}

static string solveFromText(const string& sc, const string& sa, const string& sb) {
    Solver S;
    vector<Fr> c = parseLine(sc);
    if (c.empty()) return "ОШИБКА: введите коэффициенты C.\n";
    S.n = (int)c.size();

    vector<vector<Fr>> A;
    for (auto& ln : splitLines(sa)) {
        vector<Fr> r = parseLine(ln);
        if (r.empty()) continue;
        if ((int)r.size() != S.n)
            return "ОШИБКА: каждая строка матрицы A должна содержать " + to_string(S.n) + " чисел (столько же, сколько в C).\n";
        A.push_back(r);
    }
    vector<Fr> b;
    for (auto& ln : splitLines(sb)) for (auto& x : parseLine(ln)) b.push_back(x);
    int m = (int)A.size();
    if (m == 0) return "ОШИБКА: введите матрицу A.\n";
    if ((int)b.size() != m)
        return "ОШИБКА: число элементов B (" + to_string(b.size()) + ") не равно числу строк A (" + to_string(m) + ").\n";
    for (int i = 0; i < m; i++)
        if (b[i] < Fr(0)) return "ОШИБКА: B[" + to_string(i + 1) + "] < 0. Приведите систему к виду с B >= 0.\n";

    // начальный единичный базис
    vector<int> basis(m, -1);
    vector<bool> used(S.n, false);
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < S.n; j++) {
            if (used[j]) continue;
            bool ok = true;
            for (int k = 0; k < m; k++) {
                Fr need = (k == i) ? Fr(1) : Fr(0);
                if (A[k][j] < need || need < A[k][j]) { ok = false; break; }
            }
            if (ok) { basis[i] = j; used[j] = true; break; }
        }
        if (basis[i] == -1)
            return "ОШИБКА: в матрице A нет единичного столбца для строки " + to_string(i + 1) +
            ". Нужна каноническая форма с единичным базисом (как в задачах 9.x).\n";
    }

    S.c = c;
    S.basis = basis;
    S.T.assign(m, vector<Fr>(S.n + 1));
    for (int i = 0; i < m; i++) {
        S.T[i][0] = b[i];
        for (int j = 0; j < S.n; j++) S.T[i][j + 1] = A[i][j];
    }
    string err = S.run();
    if (!err.empty()) return S.log + "\nОШИБКА: " + err + "\n";
    return S.log;
}

// ======================================================================= GUI (SDL3)
static SDL_Renderer* gRen = nullptr;
static TTF_Font* gFont = nullptr;
static float CW = 10, LH = 20;       // ширина символа и высота строки (моноширинный шрифт)

struct CTex { SDL_Texture* t; float w, h; };
static map<string, CTex> gCache;

static void clearCache() {
    for (auto& kv : gCache) SDL_DestroyTexture(kv.second.t);
    gCache.clear();
}

static float drawText(float x, float y, const string& s, SDL_Color col) {
    if (s.empty()) return 0;
    string key = string((const char*)&col, 3) + s;
    auto it = gCache.find(key);
    if (it == gCache.end()) {
        if (gCache.size() > 4000) clearCache();
        SDL_Surface* sf = TTF_RenderText_Blended(gFont, s.c_str(), 0, col);
        if (!sf) return 0;
        SDL_Texture* tx = SDL_CreateTextureFromSurface(gRen, sf);
        CTex ct{ tx, (float)sf->w, (float)sf->h };
        SDL_DestroySurface(sf);
        if (!tx) return 0;
        it = gCache.emplace(key, ct).first;
    }
    SDL_FRect dst{ x, y, it->second.w, it->second.h };
    SDL_RenderTexture(gRen, it->second.t, nullptr, &dst);
    return it->second.w;
}

static void fillRect(const SDL_FRect& r, SDL_Color c) {
    SDL_SetRenderDrawColor(gRen, c.r, c.g, c.b, c.a);
    SDL_RenderFillRect(gRen, &r);
}
static void frameRect(const SDL_FRect& r, SDL_Color c) {
    SDL_SetRenderDrawColor(gRen, c.r, c.g, c.b, c.a);
    SDL_RenderRect(gRen, &r);
}
static void setClip(const SDL_FRect* r) {
    if (!r) { SDL_SetRenderClipRect(gRen, nullptr); return; }
    SDL_Rect c{ (int)r->x, (int)r->y, (int)r->w, (int)r->h };
    SDL_SetRenderClipRect(gRen, &c);
}
static bool inside(const SDL_FRect& r, float x, float y) {
    return x >= r.x && x < r.x + r.w && y >= r.y && y < r.y + r.h;
}

// ---- палитра
static const SDL_Color COL_BG{ 28, 30, 36, 255 }, COL_FIELD{ 40, 43, 52, 255 }, COL_OUT{ 20, 22, 27, 255 },
COL_TEXT{ 230, 230, 230, 255 }, COL_LABEL{ 150, 165, 190, 255 }, COL_FOCUS{ 90, 160, 255, 255 },
COL_BORDER{ 70, 75, 90, 255 }, COL_BTN{ 55, 85, 145, 255 }, COL_BTN_HOT{ 80, 115, 190, 255 },
COL_HEAD{ 240, 200, 90, 255 }, COL_OK{ 110, 220, 130, 255 }, COL_ERR{ 255, 110, 110, 255 },
COL_STEP{ 130, 190, 255, 255 }, COL_DIM{ 140, 145, 160, 255 };

// ---- текстовое поле
struct Field {
    string text;
    size_t cur = 0;
    bool multi = false;
    int firstLine = 0, firstCol = 0;
    int visLines = 1;
    SDL_FRect r{};
};

static vector<size_t> lineStarts(const string& t) {
    vector<size_t> ls{ 0 };
    for (size_t i = 0; i < t.size(); i++) if (t[i] == '\n') ls.push_back(i + 1);
    return ls;
}
static void cursorLC(const Field& f, int& line, int& col) {
    line = 0; size_t ls = 0;
    for (size_t i = 0; i < f.cur; i++) if (f.text[i] == '\n') { line++; ls = i + 1; }
    col = u8len(f.text.substr(ls, f.cur - ls));
}
static size_t posFromLC(const string& t, int line, int col) {
    vector<size_t> ls = lineStarts(t);
    line = max(0, min(line, (int)ls.size() - 1));
    size_t start = ls[line];
    size_t end = (line + 1 < (int)ls.size()) ? ls[line + 1] - 1 : t.size();
    size_t i = start; int c = 0;
    while (i < end && c < max(0, col)) { i = u8next(t, i); c++; }
    return i;
}
static void ensureVisible(Field& f) {
    int line, col; cursorLC(f, line, col);
    int visCols = max(1, (int)((f.r.w - 12) / CW));
    if (line < f.firstLine) f.firstLine = line;
    if (line >= f.firstLine + f.visLines) f.firstLine = line - f.visLines + 1;
    if (col < f.firstCol) f.firstCol = col;
    if (col >= f.firstCol + visCols) f.firstCol = col - visCols + 1;
}
static void insertText(Field& f, string s) {
    string clean;
    for (char ch : s) {
        if (ch == '\r') continue;
        if (ch == '\n' && !f.multi) clean += ' ';
        else clean += ch;
    }
    f.text.insert(f.cur, clean);
    f.cur += clean.size();
    ensureVisible(f);
}

static void keyInField(Field& f, SDL_Keycode k, bool ctrl) {
    int line, col;
    if (ctrl && k == SDLK_V) {
        if (SDL_HasClipboardText()) {
            char* cb = SDL_GetClipboardText();
            if (cb) { insertText(f, cb); SDL_free(cb); }
        }
        return;
    }
    if (ctrl && k == SDLK_C) { SDL_SetClipboardText(f.text.c_str()); return; }
    switch (k) {
    case SDLK_BACKSPACE:
        if (f.cur > 0) { size_t p = u8prev(f.text, f.cur); f.text.erase(p, f.cur - p); f.cur = p; }
        break;
    case SDLK_DELETE:
        if (f.cur < f.text.size()) { size_t n = u8next(f.text, f.cur); f.text.erase(f.cur, n - f.cur); }
        break;
    case SDLK_LEFT:  f.cur = u8prev(f.text, f.cur); break;
    case SDLK_RIGHT: f.cur = u8next(f.text, f.cur); break;
    case SDLK_HOME:  cursorLC(f, line, col); f.cur = posFromLC(f.text, line, 0); break;
    case SDLK_END:   cursorLC(f, line, col); f.cur = posFromLC(f.text, line, 1 << 20); break;
    case SDLK_UP:    if (f.multi) { cursorLC(f, line, col); if (line > 0) f.cur = posFromLC(f.text, line - 1, col); } break;
    case SDLK_DOWN:  if (f.multi) { cursorLC(f, line, col); f.cur = posFromLC(f.text, line + 1, col); } break;
    case SDLK_RETURN:
    case SDLK_KP_ENTER:
        if (f.multi) insertText(f, "\n");
        break;
    default: break;
    }
    ensureVisible(f);
}

static void drawField(const Field& f, bool focused, bool blink) {
    fillRect(f.r, COL_FIELD);
    SDL_FRect clip{ f.r.x + 1, f.r.y + 1, f.r.w - 2, f.r.h - 2 };
    setClip(&clip);
    vector<size_t> ls = lineStarts(f.text);
    for (int i = 0; i < f.visLines; i++) {
        int li = f.firstLine + i;
        if (li >= (int)ls.size()) break;
        size_t end = (li + 1 < (int)ls.size()) ? ls[li + 1] - 1 : f.text.size();
        string ln = f.text.substr(ls[li], end - ls[li]);
        ln = ln.substr(u8advance(ln, 0, f.firstCol));
        drawText(f.r.x + 6, f.r.y + 6 + i * LH, ln, COL_TEXT);
    }
    if (focused && blink) {
        int line, col; cursorLC(f, line, col);
        SDL_FRect cr{ f.r.x + 6 + (col - f.firstCol) * CW, f.r.y + 6 + (line - f.firstLine) * LH, 2, LH };
        fillRect(cr, COL_FOCUS);
    }
    setClip(nullptr);
    frameRect(f.r, focused ? COL_FOCUS : COL_BORDER);
}

// ---- панель вывода
struct OutPanel {
    vector<string> lines;
    int maxLen = 0;
    float sx = 0, sy = 0;
    SDL_FRect r{};
    void set(const string& s) {
        lines = splitLines(s);
        maxLen = 0;
        for (auto& l : lines) maxLen = max(maxLen, u8len(l));
        sx = sy = 0;
    }
    float maxY() const { return max(0.f, lines.size() * LH + 12 - r.h); }
    float maxX() const { return max(0.f, maxLen * CW + 20 - r.w); }
    void clamp() { sy = max(0.f, min(sy, maxY())); sx = max(0.f, min(sx, maxX())); }
};

static SDL_Color lineColor(const string& l) {
    auto sw = [&](const char* p) { return l.rfind(p, 0) == 0; };
    if (sw("ОШИБКА")) return COL_ERR;
    if (sw("---") || sw("Отсечение")) return COL_HEAD;
    if (sw("===") || sw("F_max") || sw("x* =")) return COL_OK;
    if (sw("Симплекс-метод:") || sw("Двойственный")) return COL_STEP;
    if (sw("Оптимум") || sw("Дополнительные") || sw("Число")) return COL_DIM;
    return COL_TEXT;
}

static void drawOut(const OutPanel& o, bool focused) {
    fillRect(o.r, COL_OUT);
    SDL_FRect clip{ o.r.x + 1, o.r.y + 1, o.r.w - 2, o.r.h - 2 };
    setClip(&clip);
    int first = max(0, (int)(o.sy / LH));
    int last = min((int)o.lines.size(), first + (int)(o.r.h / LH) + 2);
    for (int i = first; i < last; i++) {
        const string& l = o.lines[i];
        if (l.empty()) continue;
        drawText(o.r.x + 8 - o.sx, o.r.y + 6 + i * LH - o.sy, l, lineColor(l));
    }
    // полосы прокрутки
    if (o.maxY() > 0) {
        float th = max(24.f, o.r.h * o.r.h / (o.lines.size() * LH + 12));
        float ty = o.r.y + (o.r.h - th) * (o.sy / o.maxY());
        fillRect(SDL_FRect{ o.r.x + o.r.w - 8, ty, 6, th }, COL_BORDER);
    }
    if (o.maxX() > 0) {
        float tw = max(24.f, o.r.w * o.r.w / (o.maxLen * CW + 20));
        float tx = o.r.x + (o.r.w - tw) * (o.sx / o.maxX());
        fillRect(SDL_FRect{ tx, o.r.y + o.r.h - 8, tw, 6 }, COL_BORDER);
    }
    setClip(nullptr);
    frameRect(o.r, focused ? COL_FOCUS : COL_BORDER);
}

// ---- кнопки
struct Button { string label; int id; SDL_FRect r{}; };
enum { B_SOLVE, B_EX17, B_EX18, B_CLEAR, B_COPY, B_ZOOM_OUT, B_ZOOM_IN };

static void setExample(Field& c, Field& a, Field& b, int k) {
    if (k == 17) { c.text = "5 8 2 0 0"; a.text = "9 -3 1 0 0\n3 1 0 1 0\n-9 3 0 0 1"; b.text = "11 11 11"; }
    else { c.text = "2 2 0 0 2"; a.text = "4 0 1 0 0\n-4 4 0 1 0\n-12 4 0 0 1"; b.text = "15 15 5"; }
    for (Field* f : { &c, &a, &b }) { f->cur = f->text.size(); f->firstLine = f->firstCol = 0; }
}

// ---- шрифт: font.ttf лежит рядом с exe (на Android — в assets), иначе системный моноширинный
static TTF_Font* openFont(int argc, char** argv, float size) {
    vector<string> cands;
    if (argc > 1) cands.push_back(argv[1]);
    const char* base = SDL_GetBasePath();
    if (base) cands.push_back(string(base) + "font.ttf");
    cands.push_back("font.ttf");                         // Android: assets/font.ttf
    cands.push_back("C:/Windows/Fonts/consola.ttf");
    cands.push_back("C:/Windows/Fonts/lucon.ttf");
    cands.push_back("/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf");
    cands.push_back("/system/fonts/DroidSansMono.ttf");
    cands.push_back("/System/Library/Fonts/Menlo.ttc");
    for (auto& p : cands) {
        SDL_IOStream* io = SDL_IOFromFile(p.c_str(), "rb");
        if (!io) continue;
        TTF_Font* f = TTF_OpenFontIO(io, true, size);
        if (f) return f;
    }
    return nullptr;
}

static float gFontPx = 0;
static void applyFontSize(float px) {
    if (!gFont || px == gFontPx) return;
    TTF_SetFontSize(gFont, px);
    gFontPx = px;
    clearCache();
    int w = 10, h = 20;
    TTF_GetStringSize(gFont, "MMMMMMMMMM", 0, &w, &h);
    CW = w / 10.0f;
    LH = (float)TTF_GetFontHeight(gFont) + 2;
}

static float uiScale(SDL_Window* win) {
#ifdef GOMORY_TEST_SCALE
    (void)win;
    return GOMORY_TEST_SCALE;
#else
    float s = SDL_GetWindowDisplayScale(win);
    return s > 0.1f ? s : 1.0f;
#endif
}

#ifdef GOMORY_TEST_W
static const int START_W = GOMORY_TEST_W, START_H = GOMORY_TEST_H;
#else
static const int START_W = 1000, START_H = 800;
#endif

int main(int argc, char** argv) {
    if (!SDL_Init(SDL_INIT_VIDEO)) {
        SDL_ShowSimpleMessageBox(SDL_MESSAGEBOX_ERROR, "Ошибка", SDL_GetError(), nullptr);
        return 1;
    }
    if (!TTF_Init()) {
        SDL_ShowSimpleMessageBox(SDL_MESSAGEBOX_ERROR, "Ошибка SDL_ttf", SDL_GetError(), nullptr);
        return 1;
    }
    SDL_Window* win = SDL_CreateWindow("Метод Гомори — целочисленное линейное программирование",
        START_W, START_H, SDL_WINDOW_RESIZABLE | SDL_WINDOW_HIGH_PIXEL_DENSITY);
    if (!win) { SDL_ShowSimpleMessageBox(SDL_MESSAGEBOX_ERROR, "Ошибка", SDL_GetError(), nullptr); return 1; }
    gRen = SDL_CreateRenderer(win, nullptr);
    if (!gRen) { SDL_ShowSimpleMessageBox(SDL_MESSAGEBOX_ERROR, "Ошибка", SDL_GetError(), nullptr); return 1; }
    SDL_SetRenderVSync(gRen, 1);
    SDL_SetWindowMinimumSize(win, 320, 400);

#ifdef __ANDROID__
    const float BASE_PX = 12.0f;     // базовый размер шрифта (умножается на плотность экрана)
    int focus = 3;                   // на телефоне не показываем клавиатуру при запуске
#else
    const float BASE_PX = 18.0f;
    int focus = 0;                   // 0=C, 1=A, 2=B, 3=вывод
#endif
    gFont = openFont(argc, argv, BASE_PX);
    if (!gFont) {
        SDL_ShowSimpleMessageBox(SDL_MESSAGEBOX_ERROR, "Ошибка",
            "Не найден шрифт font.ttf (моноширинный, с кириллицей).\nПоложите его рядом с exe или передайте путь первым аргументом.", win);
        return 1;
    }
    float zoom = 1.0f;

    Field fC, fA, fB;
    fA.multi = true;
    fA.visLines = 5;
    setExample(fC, fA, fB, 17);
    OutPanel out;
    out.set("Введите C, A, B и нажмите «Решить».\n\n"
        "F = C·x → max,  A·x = B,\n"
        "x ≥ 0, x — целые.\n"
        "В A нужен единичный базис\n");
    vector<Button> btns{ { "Решить", B_SOLVE },{ "Пример 9.17", B_EX17 },{ "Пример 9.18", B_EX18 },
                        { "Очистить", B_CLEAR },{ "Копировать", B_COPY },{ "A-", B_ZOOM_OUT },{ "A+", B_ZOOM_IN } };
    string lastResult;
    bool textActive = false;
    bool dragOut = false;
    float dragX = 0, dragY = 0;

    auto doSolve = [&]() {
        string res;
        try { res = solveFromText(fC.text, fA.text, fB.text); }
        catch (exception& e) { res = string("ОШИБКА: ") + e.what() + "\n"; }
        lastResult = res;
        out.set(res);
    };

#ifdef GOMORY_SELFTEST
    int selftestFrames = 0;
#endif

    bool running = true;
    while (running) {
        // ---------- масштаб и размер шрифта
        float scale = uiScale(win);
        applyFontSize(SDL_roundf(BASE_PX * scale * zoom));

        // ---------- раскладка
        int rw = 0, rh = 0;
        SDL_GetCurrentRenderOutputSize(gRen, &rw, &rh);
        float L = 0, T = 0, W0 = (float)rw, H0 = (float)rh;
        {
            SDL_Rect sa{};
            int ww = 0, wh = 0;
            SDL_GetWindowSize(win, &ww, &wh);
            if (SDL_GetWindowSafeArea(win, &sa) && sa.w > 0 && sa.h > 0 && ww > 0 && wh > 0) {
                float kx = (float)rw / ww, ky = (float)rh / wh;
                L = sa.x * kx; T = sa.y * ky; W0 = sa.w * kx; H0 = sa.h * ky;
            }
        }
        float pad = max(8.0f, LH * 0.45f), W = W0 - 2 * pad, y = T + pad, X0 = L + pad;
        float labelH = LH, fieldH1 = LH + 12, fieldHA = fA.visLines * LH + 12;
        float yl1 = y; y += labelH + 2; fC.r = { X0, y, W, fieldH1 }; y += fieldH1 + 8;
        float yl2 = y; y += labelH + 2; fA.r = { X0, y, W, fieldHA }; y += fieldHA + 8;
        float yl3 = y; y += labelH + 2; fB.r = { X0, y, W, fieldH1 }; y += fieldH1 + 10;
        float bh = LH + 14, gap = 8, bx = X0, by = y;
        for (auto& b : btns) {
            float bw = u8len(b.label) * CW + CW * 2.4f;
            if (bx + bw > X0 + W && bx > X0) { bx = X0; by += bh + gap; }
            b.r = { bx, by, bw, bh };
            bx += bw + gap;
        }
        y = by + bh + 10;
        out.r = { X0, y, W, max(60.0f, T + H0 - y - pad) };
        out.clamp();

        // ---------- события
        SDL_Event e;
        bool got = SDL_WaitEventTimeout(&e, 250);
        while (got) {
            SDL_ConvertEventToRenderCoordinates(gRen, &e);   // окно -> пиксели рендера (учёт DPI)
            Field* flds[3] = { &fC, &fA, &fB };
            switch (e.type) {
            case SDL_EVENT_QUIT: running = false; break;
            case SDL_EVENT_RENDER_TARGETS_RESET:
            case SDL_EVENT_RENDER_DEVICE_RESET:
                clearCache();                                // текстуры могли быть потеряны (Android)
                break;
            case SDL_EVENT_TEXT_INPUT:
                if (focus < 3) insertText(*flds[focus], e.text.text);
                break;
            case SDL_EVENT_KEY_DOWN: {
                SDL_Keycode k = e.key.key;
                bool ctrl = (e.key.mod & SDL_KMOD_CTRL) != 0, shift = (e.key.mod & SDL_KMOD_SHIFT) != 0;
                bool enter = (k == SDLK_RETURN || k == SDLK_KP_ENTER);
                if (k == SDLK_TAB) { focus = (focus + (shift ? 3 : 1)) % 4; break; }
                if (ctrl && enter) { doSolve(); focus = 3; break; }
                if (enter && focus == 0) { focus = 1; break; }                 // C -> A
                if (enter && focus == 2) { doSolve(); focus = 3; break; }      // Enter в B = «Решить»
                if (k == SDLK_ESCAPE) break;
                if (focus < 3) keyInField(*flds[focus], k, ctrl);
                else {
                    if (ctrl && k == SDLK_C) SDL_SetClipboardText(lastResult.c_str());
                    if (k == SDLK_UP) out.sy -= LH;
                    if (k == SDLK_DOWN) out.sy += LH;
                    if (k == SDLK_LEFT) out.sx -= CW * 4;
                    if (k == SDLK_RIGHT) out.sx += CW * 4;
                    if (k == SDLK_PAGEUP) out.sy -= out.r.h - LH;
                    if (k == SDLK_PAGEDOWN) out.sy += out.r.h - LH;
                    if (k == SDLK_HOME) out.sy = out.sx = 0;
                    if (k == SDLK_END) out.sy = out.maxY();
                    out.clamp();
                }
                break;
            }
            case SDL_EVENT_MOUSE_BUTTON_DOWN:       // касание пальцем приходит как левая кнопка мыши
                if (e.button.button == SDL_BUTTON_LEFT) {
                    float mx = e.button.x, my = e.button.y;
                    bool hit = false;
                    for (int i = 0; i < 3; i++) {
                        Field& f = *flds[i];
                        if (inside(f.r, mx, my)) {
                            focus = i; hit = true;
                            int line = f.firstLine + (int)((my - f.r.y - 6) / LH);
                            int col = f.firstCol + (int)((mx - f.r.x - 6) / CW + 0.5f);
                            if (my < f.r.y + 6) line = f.firstLine;
                            f.cur = posFromLC(f.text, f.multi ? line : 0, col);
                        }
                    }
                    if (!hit && inside(out.r, mx, my)) {
                        focus = 3; hit = true;
                        dragOut = true; dragX = mx; dragY = my;
                    }
                    for (auto& b : btns) {
                        if (!inside(b.r, mx, my)) continue;
                        switch (b.id) {
                        case B_SOLVE: doSolve(); focus = 3; break;
                        case B_EX17: setExample(fC, fA, fB, 17); break;
                        case B_EX18: setExample(fC, fA, fB, 18); break;
                        case B_CLEAR:
                            for (Field* f : flds) { f->text.clear(); f->cur = 0; f->firstLine = f->firstCol = 0; }
                            break;
                        case B_COPY: SDL_SetClipboardText(lastResult.c_str()); break;
                        case B_ZOOM_OUT: zoom = max(0.5f, zoom / 1.15f); break;
                        case B_ZOOM_IN:  zoom = min(3.0f, zoom * 1.15f); break;
                        }
                    }
                }
                break;
            case SDL_EVENT_MOUSE_MOTION:
                if (dragOut) {                                   // прокрутка вывода перетаскиванием
                    out.sx -= e.motion.x - dragX;
                    out.sy -= e.motion.y - dragY;
                    dragX = e.motion.x; dragY = e.motion.y;
                    out.clamp();
                }
                break;
            case SDL_EVENT_MOUSE_BUTTON_UP:
                dragOut = false;
                break;
            case SDL_EVENT_MOUSE_WHEEL: {
                float mx = e.wheel.mouse_x, my = e.wheel.mouse_y;
                if (inside(out.r, mx, my)) {
                    bool shift = (SDL_GetModState() & SDL_KMOD_SHIFT) != 0;
                    if (shift) out.sx -= e.wheel.y * CW * 6;
                    else out.sy -= e.wheel.y * LH * 3;
                    out.sx -= e.wheel.x * CW * 6;
                    out.clamp();
                }
                else if (inside(fA.r, mx, my)) {
                    int total = (int)lineStarts(fA.text).size();
                    fA.firstLine = max(0, min(fA.firstLine - (int)e.wheel.y, max(0, total - fA.visLines)));
                }
                break;
            }
            default: break;
            }
            got = SDL_PollEvent(&e);
        }

        // ---------- экранная клавиатура: показываем только когда выбрано поле ввода
        bool wantText = focus < 3;
        if (wantText != textActive) {
            if (wantText) SDL_StartTextInput(win); else SDL_StopTextInput(win);
            textActive = wantText;
        }
        if (wantText) {
            const Field& f = (focus == 0) ? fC : (focus == 1 ? fA : fB);
            float x0, y0, x1, y1;
            SDL_RenderCoordinatesToWindow(gRen, f.r.x, f.r.y, &x0, &y0);
            SDL_RenderCoordinatesToWindow(gRen, f.r.x + f.r.w, f.r.y + f.r.h, &x1, &y1);
            SDL_Rect area{ (int)x0, (int)y0, (int)(x1 - x0), (int)(y1 - y0) };
            SDL_SetTextInputArea(win, &area, 0);
        }

        // ---------- отрисовка
        SDL_SetRenderDrawColor(gRen, COL_BG.r, COL_BG.g, COL_BG.b, 255);
        SDL_RenderClear(gRen);
        drawText(X0, yl1, "C — целевая функция (F → max):", COL_LABEL);
        drawText(X0, yl2, "A — матрица (строка = уравнение):", COL_LABEL);
        drawText(X0, yl3, "B — правые части (через пробел):", COL_LABEL);
        bool blink = (SDL_GetTicks() / 500) % 2 == 0;
        drawField(fC, focus == 0, blink);
        drawField(fA, focus == 1, blink);
        drawField(fB, focus == 2, blink);
        float mx, my; SDL_GetMouseState(&mx, &my);
        SDL_RenderCoordinatesFromWindow(gRen, mx, my, &mx, &my);
        for (auto& b : btns) {
            fillRect(b.r, inside(b.r, mx, my) ? COL_BTN_HOT : COL_BTN);
            float tw = u8len(b.label) * CW;
            drawText(b.r.x + (b.r.w - tw) / 2, b.r.y + (b.r.h - LH) / 2, b.label, COL_TEXT);
        }
        drawOut(out, focus == 3);
        SDL_RenderPresent(gRen);

#ifdef GOMORY_SELFTEST
        if (++selftestFrames == 2) doSolve();
        if (selftestFrames == 4) {
            SDL_Surface* sf = SDL_RenderReadPixels(gRen, nullptr);
            if (sf) { SDL_SaveBMP(sf, "shot.bmp"); SDL_DestroySurface(sf); }
            running = false;
        }
#endif
    }

    clearCache();
    TTF_CloseFont(gFont);
    TTF_Quit();
    SDL_DestroyRenderer(gRen);
    SDL_DestroyWindow(win);
    SDL_Quit();
    return 0;
}
