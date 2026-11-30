// Normal-position formula (Section 5 of the paper), n = 1..N (default 9). For every position with P2 to move that arises
// when P1 follows the paper's strategy against every P2, compute the exact value with P1 then playing freely (P1
// minimises her boxes, P2 maximises them) and require it to equal ceil( sum_s ceil((a_s + p_s)/2) / 2 ), where a_s, p_s
// are the attackable and pending boxes of segment s. Positions identify the two horizontals of a box. Where the strategy
// leaves a choice (F3, F4, Phase II) P1 takes the leftmost eligible edge, as in strategy.cpp; independent/check.cpp
// covers every permitted choice for the strategy itself. Exits 1 on any
// mismatch.   c++ -O2 -std=c++17 -o formula formula.cpp && ./formula 9
// (The comments below describe the strategy, shared verbatim with strategy.cpp.)
//  - Lemma 4: after each P1 reply in Phase I, every box with h >= 1 has a drawn interior side, every box with h = 2 has
//    all interior sides drawn; no edge ever completes two boxes; P1 completes boxes in Phase I only on cashes.
//  - Lemma 6: over each P2 turn and P1's reply, Phi never increases and falls by >= 1 for each box P1 completes.
//  - Phase II: P1 always has an edge that completes nothing.
//  - Worst case: the most boxes any P2 makes P1 complete equals floor((n-1)/4).
// Prints one line per n and exits 1 on any failure.   c++ -O2 -std=c++17 -o strategy strategy.cpp && ./strategy 10
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <unordered_set>
using namespace std;

static int n;
static long long P3[20];
static int fails = 0;
#define CHECK(c, msg) do { if (!(c)) { if (fails++ < 10) printf("FAIL n=%d: %s\n", n, msg); } } while (0)

// position: v = bitmask of drawn verticals v_0..v_n; hc = base-3 digits h_b (drawn horizontals of box b)
static int hc_(long long hc, int b) { return (hc / P3[b]) % 3; }
static bool vd(unsigned v, int j) { return (v >> j) & 1; }
static bool full(unsigned v, long long hc) {
  if (v != (1u << (n + 1)) - 1) return false;
  for (int b = 0; b < n; b++) if (hc_(hc, b) < 2) return false;
  return true; }
static bool complete(unsigned v, long long hc, int b) { return vd(v, b) && vd(v, b + 1) && hc_(hc, b) == 2; }
static bool legal(unsigned v, long long hc, int m) { return m <= n ? !vd(v, m) : hc_(hc, m - n - 1) < 2; }
// edges: 0..n verticals, n+1..2n horizontal of box m-n-1. Returns boxes completed (asserts never two).
static int play(unsigned& v, long long& hc, int m) {
  int k = 0;
  if (m <= n) { v |= 1u << m; if (m > 0 && complete(v, hc, m - 1)) k++; if (m < n && complete(v, hc, m)) k++; }
  else { int b = m - n - 1; hc += P3[b]; if (complete(v, hc, b)) k++; }
  CHECK(k <= 1, "an edge completed two boxes");
  return k; }
static bool interior(int m) { return m >= 1 && m <= n - 1; }
static bool phase1(unsigned v) { for (int j = 1; j < n; j++) if (!vd(v, j)) return true; return false; }
static bool attackable(unsigned v, long long hc, int b) {
  return b >= 1 && b <= n - 2 && hc_(hc, b) == 0 && !vd(v, b) && !vd(v, b + 1); }
static bool pending(unsigned v, long long hc, int b) {
  return b >= 1 && b <= n - 2 && hc_(hc, b) == 1 && (vd(v, b) != vd(v, b + 1)); }
static int Phi(unsigned v, long long hc) {
  int P = 0, S = 0, a = 0;
  for (int b = 0; b < n; b++) if (pending(v, hc, b)) P++;
  for (int b = 0; b < n; b++) {  // segments end at drawn interior verticals; count attackable boxes per segment
    if (attackable(v, hc, b)) a++;
    if (b == n - 1 || vd(v, b + 1)) { S += (a + 1) / 2; a = 0; } }
  return (P + S + 1) / 2; }
static int runpos(unsigned v, long long hc, int b) { int i = 1; while (attackable(v, hc, b - i)) i++; return i; }

// P1's strategy. last = last edge of P2's turn (-1 if none), cont = P1 continuing after her own completion.
static int freeMove(unsigned v, long long hc) {
  for (int b = 1; b <= n - 2; b++) if (pending(v, hc, b)) return vd(v, b) ? b + 1 : b;                    // F1
  for (int b = 1; b <= n - 3; b++)
    if (attackable(v, hc, b) && attackable(v, hc, b + 1) && !attackable(v, hc, b - 1)) return b + 1;     // F2
  for (int b = 1; b <= n - 2; b++) if (attackable(v, hc, b)) return b;                                   // F3
  for (int j = 1; j < n; j++) if (!vd(v, j)) return j;                                                   // F4
  return -1; }
static int choose(unsigned v, long long hc, int last, bool cont, int& rule) {
  if (phase1(v)) {
    if (!cont && last > n) {
      int b = last - n - 1; long long before = hc - P3[b];
      if (attackable(v, before, b)) { rule = 1; return runpos(v, before, b) % 2 ? b + 1 : b; }           // R1
    }
    if (!cont && last >= 0 && !interior(last)) {                                                           // R2
      int b = last == 0 ? 0 : last == n ? n - 1 : last - n - 1;
      int u = 0, j = -1; for (int s : {b, b + 1}) if (interior(s) && !vd(v, s)) { u++; j = s; }
      if (u == 1) { rule = 2; return j; }
    }
    rule = 3; return freeMove(v, hc);
  }
  rule = 4;
  for (int m = 0; m <= 2 * n; m++) if (legal(v, hc, m)) { unsigned v2 = v; long long h2 = hc; if (!play(v2, h2, m)) return m; }
  CHECK(false, "Phase II: P1 has no edge that completes nothing");
  for (int m = 0; m <= 2 * n; m++) if (legal(v, hc, m)) return m;
  return -1; }
static void invariants(unsigned v, long long hc) {
  if (!phase1(v)) return;
  for (int b = 0; b < n; b++) {
    int h = hc_(hc, b); bool l = b >= 1 && b <= n - 1 ? vd(v, b) : true, r = b + 1 <= n - 1 ? vd(v, b + 1) : true;
    bool hasInt = (b >= 1) || (b + 1 <= n - 1);
    if (h >= 1 && hasInt) CHECK((b >= 1 && vd(v, b)) || (b + 1 <= n - 1 && vd(v, b + 1)), "Lemma 4.1: h>=1 box without a drawn interior side");
    if (h == 2) CHECK(l && r, "Lemma 4.1: h=2 box with an undrawn interior side");
  } }
// P1's whole reply to P2's turn ending in `last`; returns boxes P1 completed.
static int reply(unsigned& v, long long& hc, int last) {
  int got = 0; bool cont = false;
  while (!full(v, hc)) {
    int rule = 0; bool wasPhase1 = phase1(v); int m = choose(v, hc, last, cont, rule);
    unsigned v0 = v; long long h0 = hc;
    int k = play(v, hc, m);
    if (k && wasPhase1) {  // Lemma 4.3: only on a cash, by R2 answering the second horizontal of a pending box
      bool cash = rule == 2 && last > n && pending(v0, h0 - P3[last - n - 1], last - n - 1);
      CHECK(cash, "Lemma 4.3: P1 completed a box other than on a cash");
    }
    if (k && !wasPhase1) CHECK(false, "P1 completed a box in Phase II");
    got += k; if (!k) break; cont = true;
  }
  return got; }


static vector<int8_t> TF1, TF2;
static int F(int who, unsigned v, long long hc) {  // exact: P1 minimises her future boxes, P2 maximises them
  if (full(v, hc)) return 0; long long k = (long long)hc * (1LL << (n + 1)) + v; vector<int8_t>& T = who == 1 ? TF1 : TF2;
  if (T[k] != -128) return T[k];
  int best = who == 1 ? 1000 : -1000;
  for (int m = 0; m <= 2 * n; m++) { if (!legal(v, hc, m)) continue; unsigned v2 = v; long long h2 = hc;
    int c = 0; if (m <= n) { v2 |= 1u << m; if (m > 0 && complete(v2, h2, m - 1)) c++; if (m < n && complete(v2, h2, m)) c++; }
    else { h2 += P3[m - n - 1]; if (complete(v2, h2, m - n - 1)) c++; }
    int val = c ? (who == 1 ? c : 0) + F(who, v2, h2) : F(3 - who, v2, h2);
    if (who == 1 ? val < best : val > best) best = val; }
  return T[k] = best; }
static int formula(unsigned v, long long hc) {
  int t = 0, a = 0, p = 0;
  for (int b = 0; b < n; b++) {
    if (attackable(v, hc, b)) a++; if (pending(v, hc, b)) p++;
    if (b == n - 1 || vd(v, b + 1)) { t += (a + p + 1) / 2; a = p = 0; } }
  return (t + 1) / 2; }
static unordered_set<unsigned long long> seen; static long long count_ = 0, mism = 0;
static void walk(unsigned v, long long hc) {  // P2 to move
  if (full(v, hc) || !phase1(v)) return;
  unsigned long long k = (unsigned long long)hc * (1ull << (n + 1)) + v; if (!seen.insert(k).second) return;
  count_++; int f = F(2, v, hc), g = formula(v, hc);
  if (f != g && mism++ < 5) printf("FAIL n=%d: exact %d, formula %d\n", n, f, g);
  for (int m = 0; m <= 2 * n; m++) { if (!legal(v, hc, m)) continue; unsigned v2 = v; long long h2 = hc; int c = play(v2, h2, m);
    if (c) walk(v2, h2); else { reply(v2, h2, m); walk(v2, h2); } } }
int main(int argc, char** argv) {
  P3[0] = 1; for (int i = 1; i < 20; i++) P3[i] = P3[i - 1] * 3;
  int N = argc > 1 ? atoi(argv[1]) : 9; long long total = 0;
  for (n = 1; n <= N; n++) {
    long long S = P3[n] * (1LL << (n + 1)); TF1.assign(S, -128); TF2.assign(S, -128); seen.clear(); count_ = 0;
    unsigned v = 0; long long hc = 0;
    if (n >= 4) play(v, hc, 2); else if (n >= 2) play(v, hc, 1); else reply(v, hc, -1);
    walk(v, hc); total += count_;
    printf("n=%d positions %lld (Phase I, P2 to move)\n", n, count_); fflush(stdout); }
  printf(mism || fails ? "FORMULA CHECK FAILED (%lld mismatches)\n" : "FORMULA CHECK PASSED: %lld positions, exact value = formula in each\n", mism ? mism : total);
  return mism || fails ? 1 : 0; }
