// Exact solver for misère 1 x n Dots-and-Boxes, n = 1..N (default 10).
// A position is the set of drawn verticals (bitmask) and h_b in {0,1,2} for each box (top and bottom of a box play the
// same role). Completing a box gives the mover another move.
//   F: P1 minimises the boxes P1 completes, P2 maximises them (P2 indifferent to its own boxes).
//   M: the misère game, each player maximising (opponent's boxes - own boxes); M = P2 boxes - P1 boxes, P1 to move.
// Requires F(n) = floor((n-1)/4) and M(n) = n - 2 floor((n-1)/4); prints SOLVE PASSED or exits 1.
//   c++ -O2 -std=c++17 -o solve solve.cpp && ./solve 10      (n = 10 needs ~0.4 GB; n = 11 ~1.5 GB without M)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
using namespace std;
static int n; static long long P3[20]; static vector<int8_t> TM, TF1, TF2;
static int hcnt(long long hc, int i) { return (hc / P3[i]) % 3; }
static long long idx(unsigned v, long long hc) { return hc * (1LL << (n + 1)) + v; }
static bool complete(unsigned v, long long hc, int i) { return ((v >> i) & 1) && ((v >> (i + 1)) & 1) && hcnt(hc, i) == 2; }
static int apply(unsigned& v, long long& hc, int m) {
  if (m <= n) { v |= 1u << m; int k = 0; if (m > 0 && complete(v, hc, m - 1)) k++; if (m < n && complete(v, hc, m)) k++; return k; }
  int i = m - n - 1; hc += P3[i]; return complete(v, hc, i) ? 1 : 0; }
static bool legal(unsigned v, long long hc, int m) { return m <= n ? !((v >> m) & 1) : hcnt(hc, m - n - 1) < 2; }
static bool over(unsigned v, long long hc) {
  if (v != (1u << (n + 1)) - 1) return false; for (int i = 0; i < n; i++) if (hcnt(hc, i) < 2) return false; return true; }
static int M(unsigned v, long long hc) {  // best (opponent future boxes - mover future boxes) for the mover
  if (over(v, hc)) return 0; long long k = idx(v, hc); if (TM[k] != -128) return TM[k];
  int best = -1000;
  for (int m = 0; m <= 2 * n; m++) { if (!legal(v, hc, m)) continue; unsigned v2 = v; long long h2 = hc; int c = apply(v2, h2, m);
    int val = c ? -c + M(v2, h2) : -M(v2, h2); if (val > best) best = val; }
  return TM[k] = best; }
static int F(int who, unsigned v, long long hc) {  // future boxes of P1
  if (over(v, hc)) return 0; long long k = idx(v, hc); vector<int8_t>& T = who == 1 ? TF1 : TF2; if (T[k] != -128) return T[k];
  int best = who == 1 ? 1000 : -1000;
  for (int m = 0; m <= 2 * n; m++) { if (!legal(v, hc, m)) continue; unsigned v2 = v; long long h2 = hc; int c = apply(v2, h2, m);
    int val = c ? (who == 1 ? c : 0) + F(who, v2, h2) : F(3 - who, v2, h2); if (who == 1 ? val < best : val > best) best = val; }
  return T[k] = best; }
int main(int argc, char** argv) {
  P3[0] = 1; for (int i = 1; i < 20; i++) P3[i] = P3[i - 1] * 3;
  int N = argc > 1 ? atoi(argv[1]) : 10; bool margin = N <= 10; int bad = 0;
  for (n = 1; n <= N; n++) {
    long long S = P3[n] * (1LL << (n + 1)); TF1.assign(S, -128); TF2.assign(S, -128);
    int f = F(1, 0, 0), want = (n - 1) / 4; TF1.clear(); TF1.shrink_to_fit(); TF2.clear(); TF2.shrink_to_fit();
    int mg = 0; if (margin) { TM.assign(S, -128); mg = M(0, 0); TM.clear(); TM.shrink_to_fit(); }
    bool ok = f == want && (!margin || mg == n - 2 * want); bad += !ok;
    printf("n=%d F=%d (floor((n-1)/4)=%d, floor((n-1)/3)=%d)%s%s\n", n, f, want, (n - 1) / 3,
           margin ? (" misere margin=" + to_string(mg)).c_str() : "", ok ? "" : "  MISMATCH"); fflush(stdout); }
  printf(bad ? "SOLVE FAILED\n" : "SOLVE PASSED\n"); return bad ? 1 : 0; }
