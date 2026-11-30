// Exact integer port of cert.py's check(): margin = lower(f(x,1,z)) - upper(f(1,1,z)) on a relatively open face.
// Probabilities at depth-left d are integers in units 1/(3*6^d); the leaf tail for the upper bound is 2/3 = 2 units.
// Face vertices are rationals (xn/xd, zn/zd); signs of affine forms are evaluated exactly in __int128.
// Input (stdin): one face per line: id k xn xd zn zd (k vertices). Output: id status N margin_num
// (margin = margin_num / (3*6^N)); status ok = margin > 0 at some N in DEPTHS, else no (margin at the last N).
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 i128;
struct Aff { ll a0, a1, a2; };
struct St { Aff s[3]; };
struct V { ll xn, xd, zn, zd; };
static vector<V> face;
static const int DEPTHS[] = {8, 10, 12, 13};
static ll U[20];  // U[d] = 3*6^d
static bool track = false; static int rootN = 0, bestLevel = 99; static Aff bestLine;  // split-line choice (cert.py: und)

static int sign_on(const Aff& L) {
    bool pos = false, neg = false;
    for (auto& v : face) {
        i128 t = (i128)L.a0 * v.xd * v.zd + (i128)L.a1 * v.xn * v.zd + (i128)L.a2 * v.zn * v.xd;
        if (t > 0) pos = true; else if (t < 0) neg = true;
    }
    if (pos && neg) return 2;  // undecided
    return pos ? 1 : (neg ? -1 : 0);
}
static Aff sub(const Aff& a, const Aff& b) { return {a.a0 - b.a0, a.a1 - b.a1, a.a2 - b.a2}; }
static Aff add(const Aff& a, const Aff& b) { return {a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2}; }

struct Key { ll v[9]; int d; bool operator==(const Key& o) const {
    for (int i = 0; i < 9; ++i) if (v[i] != o.v[i]) return false; return d == o.d; } };
struct KH { size_t operator()(const Key& k) const { size_t h = k.d * 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < 9; ++i) h = (h ^ (size_t)k.v[i]) * 0x100000001B3ULL + (h >> 29); return h; } };

static const int PI[3] = {0, 0, 1}, PJ[3] = {1, 2, 2};
struct Bound {
    bool lower; unordered_map<Key, ll, KH> memo;
    ll g(const St& s, int d);
    ll pair_val(const St& s, int i, int j, int sg, int d) {
        // value in units U[d-1]
        Aff m = (sg <= 0) ? s.s[i] : s.s[j];
        ll v = 0;
        for (int o = 0; o < 2; ++o) {
            int w = o == 0 ? i : j, l = o == 0 ? j : i;
            St t = s; t.s[w] = add(t.s[w], m); t.s[l] = sub(t.s[l], m);
            bool poorer_loses = (sg < 0 && l == i) || (sg > 0 && l == j) || sg == 0;
            if (!poorer_loses) v += g(t, d - 1);
            else if (l == 0) v += U[d - 1];
        }
        return v;
    }
};
ll Bound::g(const St& s, int d) {
    if (d == 0) return lower ? 0 : 2;
    for (int p = 0; p < 3; ++p)
        if (llabs(s.s[p].a0) >= (1LL << 20) || llabs(s.s[p].a1) >= (1LL << 20) || llabs(s.s[p].a2) >= (1LL << 20)) {
            fprintf(stderr, "coefficient overflow guard\n"); exit(3); }
    Key k; for (int p = 0; p < 3; ++p) { k.v[3*p] = s.s[p].a0; k.v[3*p+1] = s.s[p].a1; k.v[3*p+2] = s.s[p].a2; } k.d = d;
    auto it = memo.find(k); if (it != memo.end()) return it->second;
    ll tot = 0;
    for (int q = 0; q < 3; ++q) {
        int i = PI[q], j = PJ[q];
        int sg = sign_on(sub(s.s[i], s.s[j]));
        if (sg == 2) {
            if (track && rootN - d <= 6 && rootN - d < bestLevel) {  // weight 6^-(N-d) >= theta = 6^-6
                Aff L = sub(s.s[i], s.s[j]);
                bool posL = L.a0 > 0 || (L.a0 == 0 && (L.a1 > 0 || (L.a1 == 0 && L.a2 > 0)));
                bestLine = posL ? L : Aff{-L.a0, -L.a1, -L.a2}; bestLevel = rootN - d;
            }
            ll best = 0; bool first = true;
            for (int c = -1; c <= 1; ++c) { ll v = pair_val(s, i, j, c, d);
                if (first || (lower ? v < best : v > best)) best = v; first = false; }
            tot += best;
        } else tot += pair_val(s, i, j, sg, d);
    }
    memo.emplace(k, tot);  // units U[d-1] summed over 6 outcomes = units U[d]
    return tot;
}
int main() {
    U[0] = 3; for (int d = 1; d < 20; ++d) U[d] = U[d - 1] * 6;
    const St SIGMA = {{{0, 1, 0}, {1, 0, 0}, {0, 0, 1}}};
    const St TAU = {{{1, 0, 0}, {1, 0, 0}, {0, 0, 1}}};
    ll id; int k, mode;  // mode 1: deep-first (8,10,12,13, split only after 13); mode 0: shallow (6, 8; split at the
                         // first depth that fails with an undecided heavy comparison), for large faces
    while (scanf("%lld %d %d", &id, &k, &mode) == 3) {
        face.assign(k, {});
        bool big = false;
        for (auto& v : face) {
            if (scanf("%lld %lld %lld %lld", &v.xn, &v.xd, &v.zn, &v.zd) != 4) return 2;
            const ll LIM = 1LL << 46;  // |coef| < 2^20 (checked below) => every product < 2^112: no __int128 overflow
            if (llabs(v.xn) >= LIM || v.xd >= LIM || llabs(v.zn) >= LIM || v.zd >= LIM || v.xd <= 0 || v.zd <= 0) big = true;
        }
        if (big) { printf("%lld big 0 0\n", id); fflush(stdout); continue; }
        Bound lo{true, {}}, hi{false, {}};
        int N = 0; ll m = 0; bool ok = false;
        static const int SHALLOW[] = {6, 8, 10, 12, 13};  // as deep, but split early when a heavy comparison is open
        const int* Ds = mode ? DEPTHS : SHALLOW; int nD = mode ? 4 : 5;
        for (int q = 0; q < nD; ++q) {
            N = Ds[q]; m = lo.g(SIGMA, N) - hi.g(TAU, N); if (m > 0) { ok = true; break; }
            if (!mode) {  // shallow: split as soon as a heavy comparison is undecided
                track = true; rootN = N; bestLevel = 99;
                Bound a{true, {}}, b{false, {}}; a.g(SIGMA, N); b.g(TAU, N); track = false;
                if (bestLevel < 99) break;
            }
        }
        if (ok) printf("%lld ok %d %lld\n", id, N, m);
        else {  // fresh tracked pass at the deepest N to choose a split line
            track = true; rootN = N; bestLevel = 99;
            Bound lo2{true, {}}, hi2{false, {}}; lo2.g(SIGMA, N); hi2.g(TAU, N); track = false;
            if (bestLevel < 99) printf("%lld split %d %lld %lld %lld %lld\n", id, N, m, bestLine.a0, bestLine.a1, bestLine.a2);
            else printf("%lld fail %d %lld\n", id, N, m);
        }
        fflush(stdout);
    }
    return 0;
}
