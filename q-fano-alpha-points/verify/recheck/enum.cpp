// Independent recheck of the enumeration behind "at most four alpha-points" (Codex report, Sections 2-3 and 5).
// Written by Claude without reusing Codex's code. Input: export/reps.txt (Codex's 5402 stars as plane point masks
// and its 35,739 representative 5-tuples). Everything else is recomputed here:
//  (1) all Desarguesian line spreads of F_2^6 as the GL_6(2)-orbit of the F_4-spread of F_64 (must be 55,552);
//  (2) every star (center + spread) of V = F_2^7 compatible with the anchors S0, S1; must be Codex's 5,400 exactly;
//      the stars compatible with S0 alone (must be 126 * 960 = 120,960);
//  (3) |Stab(S0,S1)| by direct search (must be 192, so Stab(S0) is transitive on compatible stars:
//      |GL_7(2)| / (127 * 55,552) / 192 = 120,960);
//  (4) anchored triangles among the 5,400 (must be 129,341,980);
//  (5) for each representative X: |Stab(X)| and a canonical form over all 20 * 192 maps carrying an ordered pair of
//      X to (S0, S1); canonical forms must be distinct and sum_X 3840 / |Stab(X)| must equal (4).
// Output: progress lines; writes recheck/planes.txt (plane -> 7 line ids) and recheck/reps_planes.txt for the LP stage.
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

  // ---------- read Codex's stars and tuples ----------
  vector<Star> cx; vector<array<int, 5>> reps;
  { ifstream f("export/reps.txt"); string tag; while (f >> tag) {
      if (tag == "S") { int i, c; f >> i >> c; Star s; s.c = c; for (int k = 0; k < 21; k++) { string h; f >> h; auto pos = h.find(':'); unsigned long long hi = stoull(h.substr(0, pos), nullptr, 16), lo = stoull(h.substr(pos + 1), nullptr, 16); M m = ((M)hi << 64) | lo; s.p[k] = planeId.at(m); } sort(s.p.begin(), s.p.end()); CHECK(i == (int)cx.size()); cx.push_back(s); }
      else { array<int, 5> t; for (auto& x : t) f >> x; reps.push_back(t); } } }
  CHECK(cx.size() == 5402 && reps.size() == 35739);
  Star S0 = cx[0], S1 = cx[1];
  CHECK(S0.c == 1 && validStar(S0) && validStar(S1) && compatible(S0, S1));
  CHECK(seen1.count(key(S0)));  // S0 is a Desarguesian star

  // maps g_c with g_c(e0) = c, to move center-1 stars to center c
  auto toCenter = [&](int c) { Map g; g.c[0] = c; int k = 1; for (int u = 1; u < 128 && k < 7; u <<= 1) { Map h = g; h.c[k] = u; bool ok = true; M sp = 0; vector<int> s = {0}; for (int i = 0; i <= k && ok; i++) { int v = h.c[i]; if (find(s.begin(), s.end(), v) != s.end()) ok = false; int n = s.size(); for (int j = 0; j < n; j++) s.push_back(s[j] ^ v); } if (ok) { g = h; k++; } } CHECK(k == 7 && invertible(g)); return g; };
  { Map g2 = toCenter(2); bool found = false; for (auto& s : at1) { Star t = imageStar(g2, s); if (key(t) == key(S1)) { found = true; break; } } CHECK(found); }  // S1 Desarguesian

  // ---------- (2) compatible stars ----------
  long long withS0 = 0; vector<Star> both; vector<long long> perCenter(128);
  for (int c = 2; c < 128; c++) { Perm g = perm(toCenter(c)); for (auto& s : at1) { Star t = imageStarP(g, s); if (compatible(S0, t)) { withS0++; perCenter[c]++; if (c != 2 && compatible(S1, t)) both.push_back(t); } } }
  for (int c = 2; c < 128; c++) CHECK(perCenter[c] == 960);
  printf("(2) stars compatible with S0: %lld (expected 120960, 960 at every center); with S0 and S1: %zu (expected 5400)\n", withS0, both.size()); fflush(stdout);
  CHECK(withS0 == 120960 && both.size() == 5400);
  unordered_map<string, int> idx; idx[key(S0)] = 0; idx[key(S1)] = 1;
  { set<string> mine, theirs; for (auto& s : both) mine.insert(key(s)); for (int i = 2; i < 5402; i++) theirs.insert(key(cx[i])); CHECK(mine == theirs); }
  for (int i = 0; i < 5402; i++) idx[key(cx[i])] = i;  // use Codex's numbering for the same (verified) set
  printf("    the 5400 stars coincide with Codex's list\n"); fflush(stdout);

  // ---------- transporter / stabilizer search ----------
  // all maps g with g(a) = A, g(b) = B for stars a, b (ordered), up to `limit` solutions
  // all maps g with g(a) = A and g(b) = B (stars a, b with distinct centers), up to `limit` of them.
  // Grow a basis of the domain one vector at a time. If some block P of a or b meets the current domain in a line,
  // the next basis vector is taken from P and its image is forced into the target block of that line's image
  // (4 choices); otherwise it is the least vector outside the domain (any image outside the image span).
  // Each block fully inside the domain must map onto a block of the target star.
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
  printf("(3) |Stab(S0,S1)| = %zu (expected 192)\n", G2.size()); fflush(stdout);
  CHECK(G2.size() == 192);
  for (auto& g : G2) CHECK(invertible(g) && key(imageStar(g, S0)) == key(S0) && key(imageStar(g, S1)) == key(S1));
  // 23,224,320 / 192 == 120,960: Stab(S0) is transitive on compatible stars
  { unsigned long long gl7 = 1; for (int i = 0; i < 7; i++) gl7 *= (128ULL - (1ULL << i)); CHECK(gl7 % (127ULL * 55552) == 0); unsigned long long st = gl7 / (127ULL * 55552); CHECK(st == 23224320ULL && st / 192 == 120960ULL && st % 192 == 0); }

  // ---------- (4) anchored triangles ----------
  int N = 5402; vector<vector<unsigned long long>> adj(N, vector<unsigned long long>((N + 63) / 64));
  long long edges = 0;
  for (int i = 2; i < N; i++) for (int j = i + 1; j < N; j++) if (compatible(cx[i], cx[j])) { adj[i][j >> 6] |= 1ULL << (j & 63); adj[j][i >> 6] |= 1ULL << (i & 63); edges++; }
  long long tri = 0;
  for (int i = 2; i < N; i++) for (int j = i + 1; j < N; j++) if (adj[i][j >> 6] >> (j & 63) & 1) { for (int k = (j + 1) >> 6; k < (N + 63) / 64; k++) { unsigned long long m = adj[i][k] & adj[j][k]; if (k == (j + 1) >> 6) m &= ~0ULL << ((j + 1) & 63); tri += __builtin_popcountll(m); } }
  printf("(4) edges %lld (expected 1728108), anchored triangles %lld (expected 129341980)\n", edges, tri); fflush(stdout);
  CHECK(edges == 1728108 && tri == 129341980LL);

  // ---------- (5) representatives ----------
  // h-images of every star under the 192 maps of Stab(S0,S1)
  vector<vector<int>> himg(192, vector<int>(N));
  for (int h = 0; h < 192; h++) for (int i = 0; i < N; i++) himg[h][i] = idx.at(key(imageStar(G2[h], cx[i])));
  set<array<int, 3>> canon; long double mass = 0; long long massNum = 0; map<int, int> mdist;
  // 3840 / m is an integer here since m divides 3840 (orbit-stabilizer); check that and sum exactly
  for (size_t r = 0; r < reps.size(); r++) {
    auto X = reps[r]; CHECK(X[0] == 0 && X[1] == 1);
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) CHECK(compatible(cx[X[i]], cx[X[j]]));
    array<int, 3> best = {INT_MAX, INT_MAX, INT_MAX}; int m = 0; array<int, 3> self = {X[2], X[3], X[4]}; sort(self.begin(), self.end());
    for (int u = 0; u < 5; u++) for (int v = 0; v < 5; v++) if (u != v) {
      auto tv = search(cx[X[u]], cx[X[v]], S0, S1, 1); CHECK(tv.size() == 1);
      array<int, 3> rest; int k = 0; for (int i = 0; i < 5; i++) if (i != u && i != v) rest[k++] = idx.at(key(imageStar(tv[0], cx[X[i]])));
      for (int h = 0; h < 192; h++) { array<int, 3> im = {himg[h][rest[0]], himg[h][rest[1]], himg[h][rest[2]]}; sort(im.begin(), im.end()); if (im < best) best = im; if (im == self) m++; }
    }
    CHECK(m >= 1 && 3840 % m == 0); massNum += 3840 / m; mdist[m]++;
    CHECK(canon.insert(best).second);
    if ((r + 1) % 1000 == 0) { printf("    reps %zu/%zu, mass so far %lld\n", r + 1, reps.size(), massNum); fflush(stdout); }
  }
  printf("(5) %zu representatives, pairwise inequivalent; sum 3840/|Stab| = %lld (expected %lld)\n", reps.size(), massNum, tri);
  for (auto& [m, c] : mdist) printf("    |Stab| = %d: %d sets\n", m, c);
  CHECK(massNum == tri);

  // ---------- export for the exact-cover stage ----------
  { ofstream f("planes.txt"); for (size_t t = 0; t < planeMask.size(); t++) { f << t; for (size_t l = 0; l < lineMask.size(); l++) if ((lineMask[l] & planeMask[t]) == lineMask[l]) f << ' ' << l; f << '\n'; } }
  { ofstream f("reps_planes.txt"); for (auto& X : reps) { set<int> ps; for (int s : X) for (int t : cx[s].p) ps.insert(t); for (int t : ps) f << t << ' '; f << '\n'; } }
  printf("PASS: enumeration recheck complete\n");
}
