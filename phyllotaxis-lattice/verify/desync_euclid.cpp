// Independent Euclidean disk-stacking simulator (Claude, 2026-12-12). Shares no code with the certificate
// programs (no hyperbolic coordinates). Used for Figure 1 and the independent check of Theorem C.
// Model: cylinder of circumference 1, diameters d = b0 + c*y (c < 0), lattice seed F(beta, 0) obeying the law.
// SCOPE: candidates are restricted to front-local placements, a triangle on a front edge (i,i+1), a rhombus
// over a notch bottom i (parents i-1,i+1) and a pentagon (parents i-1,i+2); the lowest valid one is placed.
// The new centre is the intersection of the two contact circles on the upper side of the parent chord. Valid =
// positive diameter and no overlap with the front disks within W neighbours on each side
// (all front disks while the front is short), periodic images included: each disk is tested at its nearest image,
// which is exact because the program asserts that every contact radius tested is below half the circumference
// (exit 5 otherwise), so every other image, parents' included, is too far to overlap. This is not a search over all pairs
// of earlier disks; Lemma 4.7 of the paper shows the restriction is exact in the regime of Theorem A.
// The run stops (exit 3) at the first pentagon or sign violation (triangle outputs of equal sign, rhombus input
// not a notch, or a rhombus apex not strictly above both parents), and exits 4 if a completed stage does not
// have F_{s+2} triangles or the step cap ends the run before max_stage completes.
// Stage labels follow Definition 2.2: seed ups carry 1, the down 2; a triangle on an edge labelled j gives the
// output edge of the same sign label j+2 and the other j+1; a rhombus passes labels by sign. Output per stage
// j: number of stage-j triangles, min and max of log(diameter) at them, their spread, and an overlap flag
// (1 if some stage-(j+1) triangle was placed before the last stage-j triangle).
// Usage: desync_euclid <beta> <h> <max_stage> [W]
// Build: clang++ -O3 -std=c++17 desync_euclid.cpp -o desync_euclid
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <queue>
#include <vector>
#include <algorithm>
#include <limits>
using namespace std;
typedef long double LD;

struct Node { LD x, y, d; int prev, next; int label_r; bool alive; }; // label_r = label of edge (this, next)
vector<Node> N;
LD b0, c;
int W = 12;

LD per(LD dx) { while (dx > 0.5L) dx -= 1; while (dx <= -0.5L) dx += 1; return dx; }

// apex tangent to A (left) and B (right), B given at relative offset (bx = A.x + dxAB)
bool apex_raw(LD ax, LD ay, LD ad, LD bx, LD by, LD bd, LD &px, LD &py, LD &pd);
// Work in coordinates relative to A (avoids cancellation once disks are tiny); the diameter law shifts with ay.
bool apex(LD ax, LD ay, LD ad, LD bx, LD by, LD bd, LD &px, LD &py, LD &pd) {
  LD saved = b0; b0 = b0 + c * ay;
  bool ok = apex_raw(0, 0, ad, bx - ax, by - ay, bd, px, py, pd);
  b0 = saved;
  if (!ok) return false;
  px += ax; py += ay; pd = b0 + c * py;
  return pd > 0;
}
bool apex_raw(LD ax, LD ay, LD ad, LD bx, LD by, LD bd, LD &px, LD &py, LD &pd) {
  // (x-ax)^2+(y-ay)^2 = ((ad+b0+c y)/2)^2 ; same for B
  // subtract: 2x(bx-ax) + 2y(by-ay) + (ax^2-bx^2) + (ay^2-by^2) = (ad-bd)(ad+bd+2b0+2cy)/4
  LD A1 = 2 * (bx - ax), B1 = 2 * (by - ay) - (ad - bd) * c / 2;
  LD C1 = (bx * bx - ax * ax) + (by * by - ay * ay) + (ad - bd) * (ad + bd + 2 * b0) / 4;
  // A1 x + B1 y = C1
  if (fabsl(A1) < 1e-30L) return false;
  // x = (C1 - B1 y)/A1 ; plug into first
  LD p = -B1 / A1, q = C1 / A1 - ax; // x - ax = p y + q
  // (p y + q)^2 + (y-ay)^2 - ((ad+b0)/2 + c y/2)^2 = 0
  LD e = (ad + b0) / 2, f = c / 2;
  LD qa = p * p + 1 - f * f, qb = 2 * p * q - 2 * ay - 2 * e * f, qc = q * q + ay * ay - e * e;
  LD disc = qb * qb - 4 * qa * qc;
  if (disc < 0) return false;
  LD s = sqrtl(disc);
  LD ys[2] = {(-qb + s) / (2 * qa), (-qb - s) / (2 * qa)};
  // choose the root on the left of A->B (apex above the chord): cross((B-A),(P-A)) > 0
  bool found = false; LD best = 0;
  for (LD yy : ys) {
    LD xx = ax + p * yy + q;
    LD cr = (bx - ax) * (yy - ay) - (by - ay) * (xx - ax);
    if (cr > 0) { if (!found || yy < best) { best = yy; px = xx; } found = true; }
  }
  if (!found) return false;
  py = best; pd = b0 + c * py;
  return pd > 0;
}

struct Cand { LD y; int kind; int a, b; LD x, d; unsigned long long ver; }; // kind 0=T on edge(a,next), 1=R parents a,b (bottom between), 2=P
struct Cmp { bool operator()(const Cand &u, const Cand &v) const { return u.y > v.y; } };
priority_queue<Cand, vector<Cand>, Cmp> pq;
vector<unsigned long long> ver; // per node version: bumped when its neighbourhood changes
int frontSize = 0;

// relative x of node j as seen from node i walking right k steps
bool valid(LD px, LD py, LD pd, int left, int skipA, int skipB, int skipC) {
  // check overlap against front nodes within W steps on each side of 'left'
  int m = min(W, frontSize);
  auto test = [&](int j) {
    if (j == skipA || j == skipB || j == skipC) return true;
    LD dx = per(N[j].x - px), dy = N[j].y - py, r = (N[j].d + pd) / 2;
    if (r >= 0.5L) { fprintf(stderr, "contact radius %Lg not below half the circumference\n", r); exit(5); }
    return dx * dx + dy * dy >= r * r * (1 - 1e-12L);
  };
  int j = left;
  for (int k = 0; k <= m; k++) { if (!test(j)) return false; j = N[j].next; }
  j = left;
  for (int k = 0; k <= m; k++) { if (!test(j)) return false; j = N[j].prev; }
  return true;
}

void offer(int i) { // offer candidates whose leftmost parent is i
  if (!N[i].alive) return;
  int j = N[i].next, k = N[j].next, l = N[k].next;
  LD px, py, pd;
  // triangle on edge (i,j)
  if (apex(N[i].x, N[i].y, N[i].d, N[i].x + per(N[j].x - N[i].x), N[j].y, N[j].d, px, py, pd))
    pq.push({py, 0, i, j, px, pd, ver[i] + ver[j]});
  // rhombus parents (i,k), bottom j
  if (frontSize >= 3) {
    LD kx = N[i].x + per(N[j].x - N[i].x) + per(N[k].x - N[j].x);
    if (apex(N[i].x, N[i].y, N[i].d, kx, N[k].y, N[k].d, px, py, pd)) pq.push({py, 1, i, k, px, pd, ver[i] + ver[j] + ver[k]});
  }
  if (frontSize >= 4) {
    LD kx = N[i].x + per(N[j].x - N[i].x) + per(N[k].x - N[j].x), lx = kx + per(N[l].x - N[k].x);
    if (apex(N[i].x, N[i].y, N[i].d, lx, N[l].y, N[l].d, px, py, pd)) pq.push({py, 2, i, l, px, pd, ver[i] + ver[j] + ver[k] + ver[l]});
  }
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: desync_euclid beta h max_stage [W]\n"); return 2; }
  LD beta = strtold(argv[1], 0), h = strtold(argv[2], 0); int maxStage = atoi(argv[3]);
  if (argc > 4) W = atoi(argv[4]);
  c = -h;
  // seed: the lattice front F(beta,0) of the paper (Definition 2.1)
  LD ua = beta, ub = beta;
  LD angs[3] = {-asinl(sinl(ua) + sinl(ub)), ua, ub};
  LD ys[4], Ls[3];
  for (int it = 0; it < 200; it++) {
    ys[0] = 0;
    for (int k = 0; k < 3; k++) { Ls[k] = (1 + c * ys[k]) / (1 - c * sinl(angs[k]) / 2); ys[k + 1] = ys[k] + Ls[k] * sinl(angs[k]); }
    if (fabsl(ys[3]) < 1e-18L) break;
    angs[0] -= ys[3] / (Ls[0] * cosl(angs[0]));
  }
  LD xs[3], yy[3], dd[3], x = 0, y = 0;
  for (int k = 0; k < 3; k++) { xs[k] = x; yy[k] = y; dd[k] = 1 + c * y; x += Ls[k] * cosl(angs[k]); y += Ls[k] * sinl(angs[k]); }
  LD lam = x; b0 = 1 / lam;
  // edges: 0->1 down (label 2), 1->2 up (label 1), 2->0 up (label 1)
  int lab[3] = {2, 1, 1};
  for (int k = 0; k < 3; k++) N.push_back({xs[k] / lam, yy[k] / lam, dd[k] / lam, (k + 2) % 3, (k + 1) % 3, lab[k], true});
  frontSize = 3; ver.assign(3, 1);
  for (int k = 0; k < 3; k++) offer(k);
  // per-stage records
  vector<long long> cnt(maxStage + 4, 0), firstIdx(maxStage + 4, -1), lastIdx(maxStage + 4, -1);
  vector<LD> lo(maxStage + 4, 1e30L), hi(maxStage + 4, -1e30L);
  long long step = 0; int failKind = -1; LD failY = 0;
  auto up = [&](int i) { int j = N[i].next; return N[j].y > N[i].y; };
  while (!pq.empty()) {
    Cand cd = pq.top(); pq.pop();
    int a = cd.a;
    if (!N[a].alive) continue;
    // revalidate structure
    int j = N[a].next, k = N[j].next, l = N[k].next;
    unsigned long long v = cd.kind == 0 ? ver[a] + ver[j] : cd.kind == 1 ? ver[a] + ver[j] + ver[k] : ver[a] + ver[j] + ver[k] + ver[l];
    int bExp = cd.kind == 0 ? j : cd.kind == 1 ? k : l;
    if (v != cd.ver || cd.b != bExp) continue;
    if (!valid(cd.x, cd.y, cd.d, a, a, bExp, -1)) continue;
    step++;
    int nn = N.size();
    if (cd.kind == 0) {
      int jl = N[a].label_r; bool wasUp = up(a);
      if (jl > maxStage + 1) break;
      cnt[jl]++; if (firstIdx[jl] < 0) firstIdx[jl] = step; lastIdx[jl] = step;
      LD ld = logl(cd.d); lo[jl] = min(lo[jl], ld); hi[jl] = max(hi[jl], ld);
      // new node between a and j; new edges (a,new) and (new,j). For an up edge: (a,new) up, (new,j) down.
      N.push_back({cd.x - floorl(cd.x), cd.y, cd.d, a, j, 0, true});
      bool leftUp = (cd.y > N[a].y);
      // same sign as splitting edge gets jl+2, other jl+1
      N[a].label_r = (leftUp == wasUp) ? jl + 2 : jl + 1;
      N[nn].label_r = ((N[j].y > cd.y) == wasUp) ? jl + 2 : jl + 1;
      if (leftUp == (N[j].y > cd.y)) { failKind = 3; failY = cd.y; break; } // outputs must have opposite signs
      N[a].next = nn; N[j].prev = nn; frontSize++;
      ver.push_back(1); ver[a]++; ver[j]++;
    } else if (cd.kind == 1) {
      // bottom j replaced; requires (a,j) down and (j,k) up
      bool e1up = up(a), e2up = up(j);
      if (e1up || !e2up) { failKind = 4; failY = cd.y; break; }
      if (!(cd.y > N[a].y && cd.y > N[k].y)) { failKind = 5; failY = cd.y; break; } // outputs: up then down
      int labDown = N[a].label_r, labUp = N[j].label_r;
      N.push_back({cd.x - floorl(cd.x), cd.y, cd.d, a, k, labDown, true}); // edge (new,k) is down
      N[a].label_r = labUp;                                               // edge (a,new) is up
      N[j].alive = false; N[a].next = nn; N[k].prev = nn;
      ver.push_back(1); ver[a]++; ver[k]++;
    } else { failKind = 2; failY = cd.y; break; } // pentagon
    // re-offer around the change
    int s = nn;
    for (int t = 0; t < 4; t++) s = N[s].prev;
    for (int t = 0; t < 8; t++) { offer(s); s = N[s].next; }
    if (step > 60000000) break;
  }
  printf("# beta %.10Lg h %.10Lg W %d steps %lld front %d fail %d\n", beta, h, W, step, frontSize, failKind);
  printf("# stage count logd_min logd_max spread overlap_flag\n");
  for (int s = 1; s <= maxStage; s++) {
    if (!cnt[s]) break;
    long long inv = 0;
    // stage s+1 triangles placed before the last stage-s triangle (needs per-event list; use index overlap)
    inv = (firstIdx[s + 1] >= 0 && firstIdx[s + 1] < lastIdx[s]) ? 1 : 0;
    printf("%d %lld %.6Lf %.6Lf %.6Lf %lld\n", s, cnt[s], lo[s], hi[s], hi[s] - lo[s], inv);
  }
  if (failKind >= 0) { printf("# stopped: kind %d at y %.6Lf\n", failKind, failY); return 3; }
  long long fa = 1, fb = 1;  // F_1, F_2
  for (int s = 1; s <= maxStage; s++) {
    long long fc = fa + fb; fa = fb; fb = fc;  // fb = F_{s+2}
    if (cnt[s] != fb) { printf("# stage %d has %lld triangles, expected %lld\n", s, cnt[s], fb); return 4; }
  }
  return 0;
}
