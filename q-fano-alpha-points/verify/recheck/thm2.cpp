// Independent recheck of Theorem 2 (involutions), stage A: enumeration. Claude's code; shares nothing with Codex's
// programs and reads none of Codex's data. Builds on enum.cpp (same geometry, stars and transporter search).
//  (1) the 55,552 Desarguesian stars at a point (as in enum.cpp);
//  (2) own anchors: S0 = the F_4-spread star at e0, S1 = the first star at center 2 compatible with S0; the 5,400
//      stars compatible with both; |Stab(S0,S1)| = 192;
//  (3) three-star sets {S0,S1,v} and four-star sets {S0,S1,a,b} (a,b compatible) up to GL_7(2): orbits found by
//      generating, from each unvisited set, all k(k-1)*192 anchored images; completeness by the orbit count
//      sum_X k(k-1)*192/|Stab(X)| = 5400 (k=3), = number of edges (k=4);
//  (4) for each representative X every involution in Stab(X) (Stab(X) = the maps among those generated that fix X),
//      up to conjugacy in Stab(X); fixed-space size recorded (Lemma 3: an automorphism of order 2 fixes 16 vectors).
// Output: thm2_cases.txt, one line per (X, involution class): k, r (stars fixed by g), g as 7 column images,
//         then the prescribed plane ids.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned __int128 M;  // set of nonzero vectors 1..127 (bit x)
static inline M bit(int x) { return (M)1 << x; }
static inline int pc(M m) { return __builtin_popcountll((unsigned long long)m) + __builtin_popcountll((unsigned long long)(m >> 64)); }
struct MH { size_t operator()(M m) const { return std::hash<unsigned long long>()((unsigned long long)m * 0x9E3779B97F4A7C15ULL ^ (unsigned long long)(m >> 64)); } };

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "CHECK FAILED line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

// ---------- geometry ----------
vector<M> planeMask; unordered_map<M, int, MH> planeId;
vector<M> lineMask; unordered_map<M, int, MH> lineId;
M spanMask(const vector<int>& g) { vector<int> s = {0}; for (int v : g) { int n = s.size(); for (int i = 0; i < n; i++) s.push_back(s[i] ^ v); } M m = 0; for (int x : s) if (x) m |= bit(x); return m; }
void geometry() {
  for (int a = 1; a < 128; a++) for (int b = a + 1; b < 128; b++) {
    M l = spanMask({a, b}); if (!lineId.count(l)) { lineId[l] = lineMask.size(); lineMask.push_back(l); }
    for (int c = b + 1; c < 128; c++) { M p = spanMask({a, b, c}); if (pc(p) == 7 && !planeId.count(p)) { planeId[p] = planeMask.size(); planeMask.push_back(p); } }
  }
  CHECK(lineMask.size() == 2667 && planeMask.size() == 11811);
}
// ---------- linear maps: images of the 7 unit vectors ----------
struct Map { int c[7]; };
static inline int ap(const Map& g, int v) { int r = 0; for (int i = 0; i < 7; i++) if (v >> i & 1) r ^= g.c[i]; return r; }
M apM(const Map& g, M m) { M r = 0; for (int x = 1; x < 128; x++) if (m & bit(x)) r |= bit(ap(g, x)); return r; }
bool invertible(const Map& g) { M seen = 0; for (int x = 1; x < 128; x++) { int y = ap(g, x); if (!y || (seen & bit(y))) return false; seen |= bit(y); } return true; }

// ---------- stars: center + 21 plane ids (sorted) ----------
struct Star { int c; array<int, 21> p; };
bool validStar(const Star& s) { M u = 0; for (int t : s.p) { M m = planeMask[t]; if (!(m & bit(s.c))) return false; if ((u & m) != bit(s.c) && u) { if ((u & m) & ~bit(s.c)) return false; } u |= m; } return pc(u) == 127; }
typedef array<unsigned char, 128> Perm;
Perm perm(const Map& g) { Perm p; p[0] = 0; for (int x = 1; x < 128; x++) p[x] = ap(g, x); return p; }
static inline M apP(const Perm& p, M m) { M r = 0; unsigned long long lo = (unsigned long long)m, hi = (unsigned long long)(m >> 64);
  while (lo) { int x = __builtin_ctzll(lo); lo &= lo - 1; r |= bit(p[x]); } while (hi) { int x = __builtin_ctzll(hi); hi &= hi - 1; r |= bit(p[x + 64]); } return r; }
Star imageStarP(const Perm& p, const Star& s) { Star r; r.c = p[s.c]; for (int i = 0; i < 21; i++) r.p[i] = planeId.at(apP(p, planeMask[s.p[i]])); sort(r.p.begin(), r.p.end()); return r; }
Star imageStar(const Map& g, const Star& s) { return imageStarP(perm(g), s); }
string key(const Star& s) { return string((const char*)s.p.data(), sizeof(int) * 21); }
// Two stars with distinct centers are compatible: the block through both centers is common, and no other pair of
// blocks shares a line (two distinct planes share a line iff they meet in 3 points).
bool compatible(const Star& a, const Star& b) {
  if (a.c == b.c) return false;
  int ca = -1, cb = -1;
  for (int t : a.p) if (planeMask[t] & bit(b.c)) ca = t;
  for (int t : b.p) if (planeMask[t] & bit(a.c)) cb = t;
  if (ca != cb) return false;
  for (int t : a.p) for (int u : b.p) if (t != u && pc(planeMask[t] & planeMask[u]) >= 3) return false;
  return true;
}

// ---------- (1) spreads at center 1 (vector e0), quotient = even vectors ----------
int gfmul(int a, int b) { int r = 0; while (b) { if (b & 1) r ^= a; b >>= 1; a <<= 1; if (a & 64) a ^= 0b1000011; } return r; }  // x^6+x+1
Star starFromSpreadLines(const vector<array<int, 3>>& L) { Star s; s.c = 1; int i = 0; for (auto& l : L) s.p[i++] = planeId.at(spanMask({1, l[0], l[1]})); CHECK(i == 21); sort(s.p.begin(), s.p.end()); return s; }

int main() {
  geometry();
  // standard F_4-spread of F_64: omega = alpha^21
  int w = 1; for (int i = 0; i < 21; i++) w = gfmul(w, 2);
  CHECK(gfmul(gfmul(w, w), w) == 1 && w != 1);
  vector<array<int, 3>> L; vector<bool> used(64);
  for (int x = 1; x < 64; x++) if (!used[x]) { int y = gfmul(w, x), z = gfmul(w, y); used[x] = used[y] = used[z] = true; CHECK((x ^ y) == z); L.push_back({x << 1, y << 1, z << 1}); }
  Star base = starFromSpreadLines(L); CHECK(validStar(base));
  // GL_6(2) on even vectors, fixing e0: transvection e1 -> e1 + e2 and the 6-cycle of e1..e6
  Map T, C; for (int i = 0; i < 7; i++) T.c[i] = C.c[i] = 1 << i;
  T.c[1] = (1 << 1) | (1 << 2); for (int i = 1; i < 7; i++) C.c[i] = 1 << (i == 6 ? 1 : i + 1);
  vector<Star> at1; unordered_map<string, int> seen1; deque<int> q;
  at1.push_back(base); seen1[key(base)] = 0; q.push_back(0);
  while (!q.empty()) { int i = q.front(); q.pop_front(); for (const Map* g : {&T, &C}) { Star s = imageStar(*g, at1[i]); auto k = key(s); if (!seen1.count(k)) { seen1[k] = at1.size(); at1.push_back(s); q.push_back(at1.size() - 1); } } }
  printf("(1) Desarguesian spreads at a point: %zu (expected 55552)\n", at1.size()); fflush(stdout);
  CHECK(at1.size() == 55552);

  // ---------- (2) own anchors and the stars compatible with both ----------
  auto toCenter = [&](int c) { Map g; g.c[0] = c; int k = 1; for (int u = 1; u < 128 && k < 7; u <<= 1) { Map h = g; h.c[k] = u; bool ok = true; vector<int> s = {0}; for (int i = 0; i <= k && ok; i++) { int v = h.c[i]; if (find(s.begin(), s.end(), v) != s.end()) ok = false; int n = s.size(); for (int j = 0; j < n; j++) s.push_back(s[j] ^ v); } if (ok) { g = h; k++; } } CHECK(k == 7 && invertible(g)); return g; };
  Star S0 = base, S1; bool got = false;
  { Perm g = perm(toCenter(2)); for (auto& s : at1) { Star t = imageStarP(g, s); if (compatible(S0, t)) { S1 = t; got = true; break; } } }
  CHECK(got && S0.c == 1 && S1.c == 2);
  vector<Star> cx = {S0, S1};
  for (int c = 3; c < 128; c++) { Perm g = perm(toCenter(c)); for (auto& s : at1) { Star t = imageStarP(g, s); if (compatible(S0, t) && compatible(S1, t)) cx.push_back(t); } }
  int N = cx.size();
  printf("(2) stars compatible with S0 and S1: %d (expected 5400)\n", N - 2); fflush(stdout);
  CHECK(N - 2 == 5400);
  unordered_map<string, int> idx; for (int i = 0; i < N; i++) { auto r = idx.emplace(key(cx[i]), i); CHECK(r.second); }
  auto search = [&](const Star& a, const Star& b, const Star& A, const Star& B, size_t limit) {
    vector<Map> out;
    vector<M> src; vector<int> who; for (int t : a.p) { src.push_back(planeMask[t]); who.push_back(0); } for (int t : b.p) { src.push_back(planeMask[t]); who.push_back(1); }
    vector<char> inA(planeMask.size()), inB(planeMask.size()); for (int t : A.p) inA[t] = 1; for (int t : B.p) inB[t] = 1;
    int im[128];
    function<void(int, M, M)> rec = [&](int d, M dom, M imgs) {   // dom, imgs: nonzero vectors of domain and image span
      if (out.size() >= limit) return;
      if (d == 7) { Map g; for (int i = 0; i < 7; i++) g.c[i] = im[1 << i]; out.push_back(g); return; }
      int x = -1; M targ = 0;
      if (d == 0) { x = a.c; targ = bit(A.c); } else if (d == 1) { x = b.c; targ = bit(B.c); }
      else {
        for (size_t i = 0; i < src.size() && x < 0; i++) { M c = src[i] & dom; if (pc(c) == 3) {
          M rest = src[i] & ~dom; for (int y = 1; y < 128; y++) if (rest & bit(y)) { x = y; break; }
          M line = 0; for (int y = 1; y < 128; y++) if (c & bit(y)) line |= bit(im[y]);
          const Star& T = who[i] ? B : A; for (int t : T.p) if ((planeMask[t] & line) == line) targ = planeMask[t] & ~line;
          CHECK(targ); } }
        if (x < 0) { for (int y = 1; y < 128; y++) if (!(dom & bit(y))) { x = y; break; } targ = 0; for (int y = 1; y < 128; y++) targ |= bit(y); }
      }
      for (int y = 1; y < 128; y++) if ((targ & bit(y)) && !(imgs & bit(y))) {
        M nd = dom | bit(x), ni = imgs | bit(y); im[x] = y;
        for (int u = 1; u < 128; u++) if (dom & bit(u)) { nd |= bit(u ^ x); ni |= bit(im[u] ^ y); im[u ^ x] = im[u] ^ y; }
        bool ok = true;
        for (size_t i = 0; i < src.size() && ok; i++) if ((src[i] & nd) == src[i] && (src[i] & dom) != src[i]) {
          M r = 0; for (int u = 1; u < 128; u++) if (src[i] & bit(u)) r |= bit(im[u]);
          auto it = planeId.find(r); ok = it != planeId.end() && (who[i] ? inB : inA)[it->second]; }
        if (ok) rec(d + 1, nd, ni);
        if (out.size() >= limit) return;
      }
    };
    im[0] = 0; rec(0, 0, 0); return out;
  };
  vector<Map> G2 = search(S0, S1, S0, S1, 100000);
  printf("    |Stab(S0,S1)| = %zu (expected 192)\n", G2.size()); fflush(stdout);
  CHECK(G2.size() == 192);
  for (auto& g : G2) CHECK(invertible(g) && key(imageStar(g, S0)) == key(S0) && key(imageStar(g, S1)) == key(S1));
  vector<vector<int>> himg(192, vector<int>(N));
  for (int h = 0; h < 192; h++) { Perm p = perm(G2[h]); for (int i = 0; i < N; i++) himg[h][i] = idx.at(key(imageStarP(p, cx[i]))); }
  vector<vector<unsigned long long>> adj(N, vector<unsigned long long>((N + 63) / 64));
  long long edges = 0;
  for (int i = 2; i < N; i++) for (int j = i + 1; j < N; j++) if (compatible(cx[i], cx[j])) { adj[i][j >> 6] |= 1ULL << (j & 63); adj[j][i >> 6] |= 1ULL << (i & 63); edges++; }
  auto isAdj = [&](int i, int j) { return (adj[i][j >> 6] >> (j & 63) & 1) != 0; };
  printf("    edges among them: %lld (expected 1728108)\n", edges); fflush(stdout);
  CHECK(edges == 1728108);

  // ---------- (3) orbits of anchored k-sets, k = 3, 4 ----------
  auto compose = [](const Map& g, const Map& t) { Map r; for (int i = 0; i < 7; i++) r.c[i] = ap(g, t.c[i]); return r; };
  auto sameMap = [](const Map& a, const Map& b) { for (int i = 0; i < 7; i++) if (a.c[i] != b.c[i]) return false; return true; };
  auto isId = [](const Map& g) { for (int i = 0; i < 7; i++) if (g.c[i] != (1 << i)) return false; return true; };
  struct Rep { vector<int> X; vector<Map> stab; };
  auto orbits = [&](int k) {
    vector<Rep> reps; unordered_set<long long> visited; long long mass = 0, total = 0; long long per = (long long)k * (k - 1) * 192;
    auto enc = [&](vector<int> v) { sort(v.begin(), v.end()); long long e = 0; for (int x : v) e = e * N + x; return e; };
    vector<vector<int>> all;
    if (k == 3) for (int v = 2; v < N; v++) all.push_back({v});
    else for (int a = 2; a < N; a++) for (int b = a + 1; b < N; b++) if (isAdj(a, b)) all.push_back({a, b});
    total = all.size();
    for (auto& rest0 : all) {
      if (visited.count(enc(rest0))) continue;
      vector<int> X = {0, 1}; for (int x : rest0) X.push_back(x);
      Rep R; R.X = X; long long self = enc(rest0); int m = 0;
      for (int u = 0; u < k; u++) for (int w = 0; w < k; w++) if (u != w) {
        auto tv = search(cx[X[u]], cx[X[w]], S0, S1, 1); CHECK(tv.size() == 1);
        vector<int> rest; for (int i = 0; i < k; i++) if (i != u && i != w) rest.push_back(idx.at(key(imageStar(tv[0], cx[X[i]]))));
        for (int h = 0; h < 192; h++) {
          vector<int> im; for (int x : rest) im.push_back(himg[h][x]);
          long long e = enc(im); visited.insert(e);
          if (e == self) { m++; R.stab.push_back(compose(G2[h], tv[0])); }
        }
      }
      CHECK(m >= 1 && per % m == 0); mass += per / m; reps.push_back(R);
    }
    printf("(3) k = %d: %zu orbits; sum %lld/|Stab| = %lld (expected %lld anchored sets); visited %zu\n", k, reps.size(), per, mass, total, visited.size());
    fflush(stdout);
    CHECK(mass == total && (long long)visited.size() == total);
    for (auto& R : reps) for (auto& s : R.stab) { CHECK(invertible(s)); set<int> img; for (int x : R.X) img.insert(idx.at(key(imageStar(s, cx[x])))); CHECK(img == set<int>(R.X.begin(), R.X.end())); }
    return reps;
  };

  // ---------- (4) involutions ----------
  FILE* out = fopen("thm2_cases.txt", "w"); CHECK(out);
  FILE* cent = fopen("thm2_cent.txt", "w"); CHECK(cent);  // per case: elements of Stab(X) commuting with g
  map<int, long long> byCent;
  for (int k : {3, 4}) {
    auto reps = orbits(k);
    long long pairs = 0, classes = 0; map<int, long long> byFix, byR;
    for (auto& R : reps) {
      vector<Map> inv; for (auto& s : R.stab) if (!isId(s) && isId(compose(s, s))) inv.push_back(s);
      pairs += inv.size();
      vector<char> done(inv.size(), 0);
      for (size_t i = 0; i < inv.size(); i++) {
        if (done[i]) continue;
        // conjugacy class of inv[i] in Stab(X): c g c^{-1}; mark members
        for (auto& c : R.stab) { Map ci; { Perm p = perm(c); for (int b = 0; b < 7; b++) for (int x = 1; x < 128; x++) if (p[x] == (1 << b)) ci.c[b] = x; }
          Map cj = compose(compose(c, inv[i]), ci); for (size_t j = 0; j < inv.size(); j++) if (sameMap(inv[j], cj)) done[j] = 1; }
        const Map& g = inv[i]; int fix = 0; for (int x = 0; x < 128; x++) if (ap(g, x) == x) fix++;
        int r = 0; for (int x : R.X) if (idx.at(key(imageStar(g, cx[x]))) == x) r++;
        byFix[fix]++; classes++;
        if (fix != 16) continue;  // Lemma 3: an involutory automorphism of a design fixes exactly 16 vectors
        byR[r]++;
        set<int> ps; for (int x : R.X) for (int t : cx[x].p) ps.insert(t);
        fprintf(out, "%d %d", k, r); for (int b = 0; b < 7; b++) fprintf(out, " %d", g.c[b]); fprintf(out, " |");
        for (int t : ps) fprintf(out, " %d", t); fprintf(out, "\n");
        int nc = 0;
        for (auto& c : R.stab) if (sameMap(compose(c, g), compose(g, c))) { nc++; for (int b = 0; b < 7; b++) fprintf(cent, "%s%d", nc == 1 && b == 0 ? "" : " ", c.c[b]); }
        fprintf(cent, "\n"); CHECK(nc >= 2); byCent[nc]++;  // contains id and g
      }
    }
    printf("(4) k = %d: %lld (set, involution) pairs, %lld up to conjugacy in Stab(X); by fixed vectors:", k, pairs, classes);
    for (auto& [f, c] : byFix) printf(" %d:%lld", f, c); printf("; with 16 fixed, by stars fixed r:");
    for (auto& [rr, c] : byR) printf(" %d:%lld", rr, c); printf("\n"); fflush(stdout);
  }
  fclose(out); fclose(cent);
  printf("(5) |C_Stab(X)(g)| over cases:"); for (auto& [a, c] : byCent) printf(" %d:%lld", a, c); printf("\n");
  printf("PASS: stage A complete\n");
}
