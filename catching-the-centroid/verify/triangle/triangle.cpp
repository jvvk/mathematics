// Computer-assisted part of "Catching the centroid": the triangle theorem.
//
// A triangle with a marked interior point is described by the barycentric coordinates w0,w1,w2 of the point and by numbers c0<=c1<=c2 with sum 1
// (scaled Gram matrix: v_i.v_j = -c_k/(w_i w_j)).  E_k and M_k are the mean and first moment of a(x) = Pr[x.Y <= 0] over the edge opposite vertex k.
// A maximising triangle satisfies F = (E0-E1, E1-E2, M0-E0/2, M1-E1/2, M2-E2/2) = 0, P = sum w_k E_k >= lam0 and a(v_i) >= lam0.
// The program covers all admissible (w0,w1,c0,c1) by boxes and discards a box only when one of these conditions fails on all of it, or when it lies in
// a small central box in which F = 0 has at most one solution (the centre, where F = 0 holds exactly: see the paper).
//
// Every bound used to discard or shrink a box is rounded outwards (nextafter after each operation). Ordinary rounding is used only for choices that do
// not affect validity: cuts, expansion points (half-widths are rounded up), the matrix C, series lengths (the tail bound is rounded up), when to shrink.
//
// Build:  c++ -O2 -std=c++17 -ffp-contract=off -o triangle triangle.cpp
// Use:    ./triangle PART PARTS [MAXBOXES]    prints DONE and exits 0 when every box of that part has been discarded; run.py runs and checks all parts.
// Assumes IEEE double precision with rounding to nearest and no contraction of a*b+c.
#include <algorithm>
#include <cassert>
#include <cerrno>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

// ---------------------------------------------------------------- directed rounding and intervals
static double down(double x) { return std::nextafter(x, -INFINITY); }
static double up(double x) { return std::nextafter(x, INFINITY); }
static double addUp(double x, double y) { return up(x + y); }
static double mulUp(double x, double y) { return up(x * y); }

static bool undefined = false;  // set when a division or a series argument leaves its safe range; the box is then subdivided

struct Interval {
  double lo, hi;
  Interval(double x = 0) : lo(x), hi(x) {}
  Interval(double a, double b) : lo(a), hi(b) {}
};
Interval operator+(Interval x, Interval y) { return {down(x.lo + y.lo), up(x.hi + y.hi)}; }
Interval operator-(Interval x) { return {-x.hi, -x.lo}; }
Interval operator-(Interval x, Interval y) { return x + (-y); }
Interval operator*(Interval x, Interval y) {
  double p = x.lo * y.lo, q = x.lo * y.hi, r = x.hi * y.lo, s = x.hi * y.hi;
  return {down(std::min({p, q, r, s})), up(std::max({p, q, r, s}))};
}
Interval inv(Interval x) {
  if (!(x.lo > 0 || x.hi < 0)) { undefined = true; return {-INFINITY, INFINITY}; }
  return {down(1 / x.hi), up(1 / x.lo)};
}
Interval operator/(Interval x, Interval y) { return x * inv(y); }
static double magnitude(Interval x) {
  assert(std::isfinite(x.lo) && std::isfinite(x.hi) && x.lo <= x.hi);
  return std::max(std::fabs(x.lo), std::fabs(x.hi));
}
static double midpoint(Interval x) { magnitude(x); return (x.lo + x.hi) / 2; }

// ---------------------------------------------------------------- the edge integrals
// D(p,q,n; z) = int_0^1 s^(p+n) (1-s)^q / (1+(z-1)s)^(n+1) ds, which is |F^(n)(z)|/n! for F(z) = int_0^1 s^p (1-s)^q / (1+(z-1)s) ds.
// It is positive and decreasing in z.  Expand in powers of u = 1-z (z <= 1) or, after s -> 1-s, of u = 1-1/z (z > 1).
// Every later term ratio is at most max(present ratio, u), which bounds the tail by a geometric series.
const double Z_MIN = .002, Z_MAX = 500;
Interval seriesD(int p, int q, int n, double z) {
  if (!(z > Z_MIN && z < Z_MAX)) { undefined = true; return 1; }
  int x = p + n + 1, y = q + 1;
  Interval u = Interval(1) - Interval(z), term(1);
  if (z > 1) {
    std::swap(x, y);
    u = Interval(1) - inv(Interval(z));
    for (int i = 0; i <= n; i++) term = term / Interval(z);
  }
  u.lo = std::max(0., u.lo);
  term = term / Interval(x);  // term = B(x,y), times z^-(n+1) when z > 1
  for (int i = 1; i < y; i++) term = term * Interval(i) / Interval(x + i);
  Interval sum(0);
  for (int m = 0; m < 60000; m++) {
    sum = {down(sum.lo + term.lo), up(sum.hi + term.hi)};
    double num = double(n + m + 1) * (x + m), den = double(m + 1) * (x + m + y);  // exact integers
    double ratioLo = down(down(u.lo * num) / den), ratioHi = up(up(u.hi * num) / den);
    term = {down(term.lo * ratioLo), up(term.hi * ratioHi)};
    double r = std::max(ratioHi, u.hi);
    if (r < 1 && term.hi < 1e-16 * sum.hi) {
      double tail = up(term.hi / down(1 - r));
      if (tail < 1e-15 * sum.hi) return {sum.lo, addUp(sum.hi, tail)};
    }
  }
  assert(!"series did not converge");
  return 0;
}
Interval rangeD(int p, int q, int n, Interval z) { return {seriesD(p, q, n, z.hi).lo, seriesD(p, q, n, z.lo).hi}; }

// ---------------------------------------------------------------- first-order jets: value and gradient, both intervals
struct Jet {
  Interval v, g[4];
  Jet(double x = 0) : v(x) {}
  Jet(Interval x) : v(x) {}
};
Jet operator+(const Jet& x, const Jet& y) { Jet r; r.v = x.v + y.v; for (int i = 0; i < 4; i++) r.g[i] = x.g[i] + y.g[i]; return r; }
Jet operator-(const Jet& x) { Jet r; r.v = -x.v; for (int i = 0; i < 4; i++) r.g[i] = -x.g[i]; return r; }
Jet operator-(const Jet& x, const Jet& y) { return x + (-y); }
Jet operator*(const Jet& x, const Jet& y) { Jet r; r.v = x.v * y.v; for (int i = 0; i < 4; i++) r.g[i] = x.g[i] * y.v + x.v * y.g[i]; return r; }
Jet inv(const Jet& x) { Jet r; r.v = inv(x.v); for (int i = 0; i < 4; i++) r.g[i] = -(r.v * r.v * x.g[i]); return r; }
Jet edgeF(int p, int q, const Jet& z) {
  Jet r; r.v = rangeD(p, q, 0, z.v);
  Interval d = -rangeD(p, q, 1, z.v);
  for (int i = 0; i < 4; i++) r.g[i] = d * z.g[i];
  return r;
}

// ---------------------------------------------------------------- second-order Taylor models on the cube [-1,1]^4
// c + sum l_i d_i + sum_{i<=j} q_ij d_i d_j + [-e,e]
static int INDEX[4][4];
struct Model {
  Interval c, l[4], q[10];
  double e;
  Model(double x = 0) : c(x), e(0) {}
  double linear() const { double s = 0; for (Interval a : l) s = addUp(s, magnitude(a)); return s; }
  double quadratic() const { double s = 0; for (Interval a : q) s = addUp(s, magnitude(a)); return s; }
  double radius() const { return addUp(addUp(linear(), quadratic()), e); }
  double norm() const { return addUp(magnitude(c), radius()); }
};
Model operator+(const Model& x, const Model& y) {
  Model r; r.c = x.c + y.c;
  for (int i = 0; i < 4; i++) r.l[i] = x.l[i] + y.l[i];
  for (int i = 0; i < 10; i++) r.q[i] = x.q[i] + y.q[i];
  r.e = addUp(x.e, y.e);
  return r;
}
Model operator-(Model x) { x.c = -x.c; for (Interval& a : x.l) a = -a; for (Interval& a : x.q) a = -a; return x; }
Model operator-(const Model& x, const Model& y) { return x + (-y); }
Model operator*(const Model& x, const Model& y) {
  Model r; r.c = x.c * y.c;
  for (int i = 0; i < 4; i++) r.l[i] = x.c * y.l[i] + y.c * x.l[i];
  for (int i = 0; i < 10; i++) r.q[i] = x.c * y.q[i] + y.c * x.q[i];
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { Interval& a = r.q[INDEX[i][j]]; a = a + x.l[i] * y.l[j]; }
  // products of degree three and four, and everything involving a remainder
  r.e = addUp(addUp(mulUp(x.e, y.norm()), mulUp(y.e, x.norm())),
              addUp(mulUp(x.linear(), y.quadratic()), mulUp(x.quadratic(), addUp(y.linear(), y.quadratic()))));
  return r;
}
Model constant(Interval a) { Model r; r.c = a; return r; }
// f(z) with f = f0 + f1 h + f2 h^2 + remainder, |remainder| <= f3 |h|^3, h = z - (constant term of z)
Model compose(Model z, Interval f0, Interval f1, Interval f2, double f3) {
  z.c = 0;
  Model r = constant(f0) + z * (constant(f1) + z * constant(f2));
  double h = z.radius();
  r.e = addUp(r.e, mulUp(h, mulUp(h, mulUp(h, f3))));
  return r;
}
Model inv(const Model& z) {
  double m = down(std::min(std::fabs(z.c.lo), std::fabs(z.c.hi)) - z.radius());
  if (!(m > 1e-9 && (z.c.lo > 0 || z.c.hi < 0))) { undefined = true; return 1; }
  Interval a = inv(z.c), b = a * a * a;
  return compose(z, a, -a * a, b, up(magnitude(b) / m));
}
Model edgeF(int p, int q, const Model& z) {
  double lo = down(z.c.lo - z.radius());
  if (!(lo > Z_MIN && z.c.hi < Z_MAX)) { undefined = true; return 1; }
  return compose(z, rangeD(p, q, 0, z.c), -rangeD(p, q, 1, z.c), rangeD(p, q, 2, z.c), seriesD(p, q, 3, lo).hi);
}

// ---------------------------------------------------------------- E_k and M_k, for X = Jet or Model
template <class X> struct Projections { X p[3]; };  // p_l = x.v_l for a point x of an edge; always sum w_l p_l = 0

// Parameter at which p_l vanishes on the segment from x to y, and the point with parameter s when p_l = 0 there.
template <class X> X zeroOf(const Projections<X>& x, const Projections<X>& y, int l) { return x.p[l] * inv(x.p[l] - y.p[l]); }
template <class X> Projections<X> pointAt(const Projections<X>& x, const Projections<X>& y, int l, const X* w, const X& s) {
  int a = (l + 1) % 3, b = (l + 2) % 3;
  Projections<X> r;
  r.p[l] = X(0);
  r.p[a] = x.p[a] + s * (y.p[a] - x.p[a]);
  r.p[b] = -(w[a] * inv(w[b])) * r.p[a];
  return r;
}
// Mean m0 and first moment m1 over the segment x -> y of the area share cut off at vertex l,
//   A_l = w_a^2 D1/D2 + 2 w_a w_b + w_b^2 D2/D1,  D1 = p_l - p_a,  D2 = p_l - p_b.
template <class X> void cornerMoments(const X* w, const Projections<X>& x, const Projections<X>& y, int l, X& m0, X& m1) {
  int a = (l + 1) % 3, b = (l + 2) % 3;
  X d0 = x.p[l] - x.p[a], d1 = y.p[l] - y.p[a], e0 = x.p[l] - x.p[b], e1 = y.p[l] - y.p[b];
  X waa = w[a] * w[a], wbb = w[b] * w[b], wab = X(2) * w[a] * w[b];
  X invD = inv(d0), invE = inv(e0), z = e1 * invE, zz = d1 * invD;
  X h1 = edgeF(1, 1, z), k1 = edgeF(1, 0, z), g1 = edgeF(0, 1, z);
  X h2 = edgeF(1, 1, zz), k2 = edgeF(1, 0, zz), g2 = edgeF(0, 1, zz);
  X p0 = d0 * invE, p1 = d1 * invE, q0 = e0 * invD, q1 = e1 * invD;
  m0 = waa * (p0 * g1 + p1 * k1) + wab + wbb * (q0 * g2 + q1 * k2);
  m1 = waa * (p0 * h1 + p1 * (k1 - h1)) + wab * X(.5) + wbb * (q0 * h2 + q1 * (k2 - h2));
}
template <class X> void edgeMoments(const X* w, const X* c, bool c0Negative, X* E, X* M) {
  Projections<X> v[3];
  X iw[3] = {inv(w[0]), inv(w[1]), inv(w[2])};
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    v[i].p[i] = (c[j] + c[k]) * iw[i] * iw[i];
    v[i].p[j] = -(c[k] * iw[i] * iw[j]);
    v[i].p[k] = -(c[j] * iw[i] * iw[k]);
  }
  for (int k = 0; k < 3; k++) {
    int i = (k + 1) % 3, j = (k + 2) % 3;
    X e(0), m(0), zero(0), one(1);
    // adds the part s0 <= t <= s1 of the edge, where a = A_l, or 1 - A_l if complement is set
    auto add = [&](const X& s0, const X& s1, const Projections<X>& from, const Projections<X>& to, int l, bool complement) {
      X m0, m1;
      cornerMoments(w, from, to, l, m0, m1);
      if (complement) { m0 = X(1) - m0; m1 = X(.5) - m1; }
      X h = s1 - s0;
      e = e + h * m0;
      m = m + h * (s0 * m0 + h * m1);
    };
    const Projections<X>&x = v[i], &y = v[j];
    if (!c0Negative) {  // all c >= 0: p_j vanishes first, then p_i
      X s1 = zeroOf(x, y, j), s2 = zeroOf(x, y, i);
      Projections<X> m1 = pointAt(x, y, j, w, s1), m2 = pointAt(x, y, i, w, s2);
      add(zero, s1, x, m1, i, true); add(s1, s2, m1, m2, k, false); add(s2, one, m2, y, j, true);
    } else if (k == 0) {  // c0 <= 0: p_0 < 0 on the whole edge opposite vertex 0
      add(zero, one, x, y, 0, false);
    } else {  // c0 <= 0, an edge at vertex 0, traversed towards vertex 0: p_t, p_0, p_o vanish in this order
      const Projections<X>&from = k == 1 ? x : y, &to = k == 1 ? y : x;
      int o = k == 1 ? 2 : 1, t = 3 - o;
      X s1 = zeroOf(from, to, t), s2 = zeroOf(from, to, 0), s3 = zeroOf(from, to, o);
      Projections<X> m1 = pointAt(from, to, t, w, s1), m2 = pointAt(from, to, 0, w, s2), m3 = pointAt(from, to, o, w, s3);
      add(zero, s1, from, m1, 0, false); add(s1, s2, m1, m2, o, true); add(s2, s3, m2, m3, t, false); add(s3, one, m3, to, 0, true);
      if (k == 2) m = e - m;  // undo the reversal
    }
    E[k] = e; M[k] = m;
  }
}
template <class X> void equations(const X* E, const X* M, X* F) {
  F[0] = E[0] - E[1]; F[1] = E[1] - E[2];
  for (int k = 0; k < 3; k++) F[2 + k] = M[k] - X(.5) * E[k];
}

// ---------------------------------------------------------------- discarding a box by a(v_i) < lam0
static Interval LAM0;
// Upper bound for a(v_i) on the box, or infinity if the signs of the c's are not settled.
double vertexBound(const Interval* w, const Interval* c, int i) {
  int j = (i + 1) % 3, k = (i + 2) % 3;
  Interval S = c[j] + c[k];
  if (!(S.lo > 0)) return INFINITY;
  double bound = -1;
  if (!(c[j].hi < 0 || c[k].hi < 0)) {  // possible case c_j, c_k >= 0: a(v_i) = 1 - A_i
    Interval cj(std::max(c[j].lo, 0.), c[j].hi), ck(std::max(c[k].lo, 0.), c[k].hi);
    Interval A = inv((Interval(1) + ck / S * w[i] / w[j]) * (Interval(1) + cj / S * w[i] / w[k]));
    bound = std::max(bound, (Interval(1) - A).hi);
  }
  for (int s = 0; s < 2; s++) {  // possible cases c_n < 0 <= c_g: a(v_i) = A_n
    int g = s == 0 ? j : k, n = s == 0 ? k : j;
    if (c[n].lo >= 0) continue;
    if (!(c[g].lo > 0)) return INFINITY;
    Interval cn(c[n].lo, std::min(c[n].hi, 0.));
    Interval A = inv((Interval(1) + S * w[n] / (w[i] * c[g])) * (Interval(1) - cn * w[n] / (w[g] * c[g])));
    bound = std::max(bound, A.hi);
  }
  return bound;
}
bool vertexBelow(const Interval* w, const Interval* c) {
  for (int i = 0; i < 3; i++) if (vertexBound(w, c, i) < LAM0.lo) return true;
  return false;
}

// Least-squares inverse of a 5x4 matrix in floating point. No accuracy is needed: any finite C gives a valid test.
bool leastSquaresInverse(const double L[5][4], double C[4][5]) {
  double H[4][9];
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) { H[i][j] = 0; for (int k = 0; k < 5; k++) H[i][j] += L[k][i] * L[k][j]; }
    for (int k = 0; k < 5; k++) H[i][4 + k] = L[k][i];
  }
  for (int k = 0; k < 4; k++) {
    int pivot = k;
    for (int i = k; i < 4; i++) if (std::fabs(H[i][k]) > std::fabs(H[pivot][k])) pivot = i;
    if (!(std::fabs(H[pivot][k]) > 1e-300)) return false;
    for (int j = 0; j < 9; j++) std::swap(H[k][j], H[pivot][j]);
    double d = H[k][k];
    for (int j = 0; j < 9; j++) H[k][j] /= d;
    for (int i = 0; i < 4; i++) if (i != k) { double f = H[i][k]; for (int j = 0; j < 9; j++) H[i][j] -= f * H[k][j]; }
  }
  for (int i = 0; i < 4; i++) for (int k = 0; k < 5; k++) { C[i][k] = H[i][4 + k]; if (!std::isfinite(C[i][k])) return false; }
  return true;
}

// ---------------------------------------------------------------- the search
// Search box. The paper shows w_i <= (1 - sqrt(2 lam0 - 1))/2, hence w_i >= sqrt(2 lam0 - 1), and -1/3 < c0 <= 1/3, 0 < c1 < 2/3.
const double W_MIN = .181, W_MAX = .4095, C0_MIN = -.3334, C0_MAX = .3334, C1_MIN = 0, C1_MAX = .6668;
const double RADIUS[4] = {.25e-5, .25e-5, 1e-5, 1e-5};  // central box, in w0, w1, c0, c1
struct Box { Interval q[4]; };

bool searchBoxCoversEverything() {
  Interval twoEps = Interval(2) * LAM0 - Interval(1);              // (1-2w)^2 >= twoEps
  Interval gap = Interval(1) - Interval(2) * Interval(W_MAX);      // so w <= W_MAX if gap > 0 and gap^2 < twoEps; and w >= sqrt(twoEps)
  Interval third = inv(Interval(3));
  return gap.lo > 0 && (gap * gap).hi < twoEps.lo && (Interval(W_MIN) * Interval(W_MIN)).hi < twoEps.lo &&
         C0_MIN < -third.hi && C0_MAX > third.hi && C1_MIN <= 0 && C1_MAX > (Interval(2) * third).hi;
}

// F has at most one zero in the central box: C.F' is within `contraction` < 1 of the identity in the weighted maximum norm.
double centralContraction(Interval third) {
  Jet w[3], c[3], E[3], M[3], F[5];
  auto evaluate = [&](double scale) {
    for (int i = 0; i < 2; i++) {
      double rw = scale * RADIUS[i], rc = scale * RADIUS[2 + i];
      w[i] = Jet(Interval(down(third.lo - rw), up(third.hi + rw))); w[i].g[i] = 1;
      c[i] = Jet(Interval(down(third.lo - rc), up(third.hi + rc))); c[i].g[2 + i] = 1;
    }
    w[2] = Jet(1) - w[0] - w[1]; c[2] = Jet(1) - c[0] - c[1];
    edgeMoments(w, c, false, E, M);
    equations(E, M, F);
  };
  evaluate(0);
  // F = 0 and P = lam0 hold exactly at the centre (proved in the paper); these enclosures only guard against programming errors
  for (int i = 0; i < 5; i++) if (!(F[i].v.lo <= 0 && F[i].v.hi >= 0 && F[i].v.hi - F[i].v.lo < 1e-11)) return INFINITY;
  Interval P = (w[0] * E[0] + w[1] * E[1] + w[2] * E[2]).v - LAM0;
  if (!(P.lo <= 0 && P.hi >= 0 && P.hi - P.lo < 1e-11)) return INFINITY;
  // guard: the gradients from the jets must agree with the linear terms of the Taylor models used in the search
  Model mw[3], mc[3], mE[3], mM[3], mF[5];
  const double h = std::ldexp(1., -20);
  for (int i = 0; i < 2; i++) { mw[i] = constant(third); mw[i].l[i] = h; mc[i] = constant(third); mc[i].l[2 + i] = h; }
  mw[2] = Model(1) - mw[0] - mw[1]; mc[2] = Model(1) - mc[0] - mc[1];
  edgeMoments(mw, mc, false, mE, mM);
  equations(mE, mM, mF);
  for (int i = 0; i < 5; i++) for (int j = 0; j < 4; j++) {
    Interval d = mF[i].l[j] - Interval(h) * F[i].g[j];
    if (!(d.lo <= 0 && d.hi >= 0 && d.hi - d.lo < 1e-9 * h)) return INFINITY;
  }
  double L[5][4], C[4][5];
  for (int i = 0; i < 5; i++) for (int j = 0; j < 4; j++) L[i][j] = midpoint(F[i].g[j]);
  if (!leastSquaresInverse(L, C)) return INFINITY;
  evaluate(1);
  double worst = 0;
  for (int i = 0; i < 4; i++) {
    double s = 0;
    for (int j = 0; j < 4; j++) {
      Interval x(i == j ? -1 : 0);
      for (int k = 0; k < 5; k++) x = x + Interval(C[i][k]) * F[k].g[j];
      s = addUp(s, up(mulUp(magnitude(x), RADIUS[j]) / RADIUS[i]));
    }
    worst = std::max(worst, s);
  }
  return undefined ? INFINITY : worst;
}

enum Verdict { DOMAIN_, CENTRAL, VERTEX, VALUE, EQUATIONS, SHRUNK, SPLIT, SPLIT_UNDEFINED, VERDICTS };

Verdict examine(Box& b, Interval third) {
  Interval* q = b.q;
  Interval w[3] = {q[0], q[1], Interval(1) - q[0] - q[1]}, c[3] = {q[2], q[3], Interval(1) - q[2] - q[3]};
  if (w[2].hi < W_MIN || w[2].lo > W_MAX || c[1].hi < c[0].lo || c[2].hi < c[1].lo) return DOMAIN_;
  w[2] = {std::max(w[2].lo, W_MIN), std::min(w[2].hi, W_MAX)};
  Interval s = c[0] + c[1];
  if ((c[0] * c[1] + (Interval(1) - s) * s).hi <= 0) return DOMAIN_;  // c0c1 + c1c2 + c2c0 > 0 is needed
  bool central = true;
  for (int i = 0; i < 4; i++) if (!(q[i].lo >= up(third.hi - RADIUS[i]) && q[i].hi <= down(third.lo + RADIUS[i]))) central = false;
  if (central) return CENTRAL;
  if (vertexBelow(w, c)) return VERTEX;

  undefined = false;
  Model mw[3], mc[3], E[3], M[3], F[5];
  double mid[4], half[4];
  for (int i = 0; i < 4; i++) {
    mid[i] = (q[i].lo + q[i].hi) / 2;
    half[i] = up(up(std::max(q[i].hi - mid[i], mid[i] - q[i].lo)));
    Model x(mid[i]); x.l[i] = half[i];
    (i < 2 ? mw[i] : mc[i - 2]) = x;
  }
  mw[2] = Model(1) - mw[0] - mw[1]; mc[2] = Model(1) - mc[0] - mc[1];
  edgeMoments(mw, mc, q[2].hi <= 0, E, M);
  if (undefined) return SPLIT_UNDEFINED;

  Model P = mw[0] * E[0] + mw[1] * E[1] + mw[2] * E[2];
  double bound = addUp(addUp(P.c.hi, P.linear()), P.e);
  for (int i = 0; i < 4; i++) for (int j = i; j < 4; j++) {
    Interval y = P.q[INDEX[i][j]];
    bound = addUp(bound, i == j ? std::max(y.hi, 0.) : magnitude(y));
  }
  if (bound < LAM0.lo) return VALUE;

  equations(E, M, F);
  for (int i = 0; i < 5; i++) if (std::max(F[i].c.lo, -F[i].c.hi) > F[i].radius()) return EQUATIONS;

  // Every zero d of F satisfies d = d - C F(d); evaluate the right side on the cube.
  double L[5][4], C[4][5];
  for (int i = 0; i < 5; i++) for (int j = 0; j < 4; j++) L[i][j] = midpoint(F[i].l[j]);
  if (!leastSquaresInverse(L, C)) return SPLIT;
  bool shrunk = false;
  Interval next[4];
  for (int i = 0; i < 4; i++) {
    Interval x(0);
    double rest = 0;
    for (int k = 0; k < 5; k++) { x = x - Interval(C[i][k]) * F[k].c; rest = addUp(rest, mulUp(std::fabs(C[i][k]), F[k].e)); }
    for (int j = 0; j < 4; j++) {
      Interval y(i == j ? 1 : 0);
      for (int k = 0; k < 5; k++) y = y - Interval(C[i][k]) * F[k].l[j];
      x = x + y * Interval(-1, 1);
    }
    for (int j = 0; j < 4; j++) for (int l = j; l < 4; l++) {
      Interval y(0);
      for (int k = 0; k < 5; k++) y = y - Interval(C[i][k]) * F[k].q[INDEX[j][l]];
      x = x + y * (j == l ? Interval(0, 1) : Interval(-1, 1));
    }
    assert(std::isfinite(rest));
    x = x + Interval(-rest, rest);
    magnitude(x);
    if (x.lo > 1 || x.hi < -1) return EQUATIONS;
    Interval z = Interval(mid[i]) + Interval(half[i]) * x;
    next[i] = {std::max(z.lo, q[i].lo), std::min(z.hi, q[i].hi)};
    if (next[i].lo > next[i].hi) return EQUATIONS;
    if (next[i].hi - next[i].lo < .6 * (q[i].hi - q[i].lo)) shrunk = true;
  }
  if (!shrunk) return SPLIT;
  for (int i = 0; i < 4; i++) q[i] = next[i];
  return SHRUNK;
}

// For recheck.py: reads boxes "w0 w1 c0 c1 h" (centre and half-width) and prints enclosures of E_k, M_k, P and upper bounds of a(v_i).
bool printEnclosures() {
  double m[4], h;
  char line[512], extra;
  while (fgets(line, sizeof line, stdin)) {
    if (sscanf(line, "%lf %lf %lf %lf %lf %c", m, m + 1, m + 2, m + 3, &h, &extra) != 5) return false;
    if (!(std::isfinite(m[0] + m[1] + m[2] + m[3]) && h > 0 && h < 1)) return false;
    Model w[3], c[3], E[3], M[3];
    Interval iw[3], ic[3];
    for (int i = 0; i < 4; i++) {
      Model x(m[i]); x.l[i] = h;
      (i < 2 ? w[i] : c[i - 2]) = x;
      (i < 2 ? iw[i] : ic[i - 2]) = Interval(down(m[i] - h), up(m[i] + h));
    }
    w[2] = Model(1) - w[0] - w[1]; c[2] = Model(1) - c[0] - c[1];
    iw[2] = Interval(1) - iw[0] - iw[1]; ic[2] = Interval(1) - ic[0] - ic[1];
    undefined = false;
    edgeMoments(w, c, m[2] + h <= 0, E, M);
    if (undefined) { puts("undefined"); continue; }
    Model P = w[0] * E[0] + w[1] * E[1] + w[2] * E[2];
    for (const Model& x : {E[0], E[1], E[2], M[0], M[1], M[2], P}) printf("%.17g %.17g ", down(x.c.lo - x.radius()), up(x.c.hi + x.radius()));
    for (int i = 0; i < 3; i++) printf("%.17g ", vertexBound(iw, ic, i));
    puts("");
  }
  return !ferror(stdin);
}

int main(int argc, char** argv) {
  if (argc == 2 && std::string(argv[1]) == "enclose") {
    for (int i = 0, n = 0; i < 4; i++) for (int j = i; j < 4; j++) INDEX[i][j] = INDEX[j][i] = n++;
    if (printEnclosures()) return 0;
    fputs("bad input record\n", stderr);
    return 2;
  }
  long args[3] = {-1, -1, 1000000};  // PART, PARTS, MAXBOXES
  bool valid = argc == 3 || argc == 4;
  for (int i = 1; valid && i < argc; i++) {
    char* end;
    errno = 0;
    args[i - 1] = strtol(argv[i], &end, 10);
    valid = *argv[i] && !*end && errno == 0;
  }
  if (!valid || args[1] < 1 || args[1] > 8192 || args[0] < 0 || args[0] >= args[1] || args[2] < 1) { puts("usage: triangle PART PARTS [MAXBOXES], 0 <= PART < PARTS <= 8192"); return 2; }
  int part = int(args[0]), parts = int(args[1]);
  long limit = args[2];
  for (int i = 0, n = 0; i < 4; i++) for (int j = i; j < 4; j++) INDEX[i][j] = INDEX[j][i] = n++;

  // lam0 = 1/3 + (ln 3)/6, with (ln 3)/2 = artanh(1/2) = sum 2^-(2k+1)/(2k+1); the tail after 40 terms is below 1e-24
  Interval artanh(0);
  for (int k = 39; k >= 0; k--) artanh = artanh + Interval(std::ldexp(1., -(2 * k + 1))) / Interval(2 * k + 1);
  artanh = artanh + Interval(0, 1e-24);
  Interval third = inv(Interval(3));
  LAM0 = third + artanh * third;

  if (!searchBoxCoversEverything()) { puts("FAIL: the search box is too small"); return 1; }
  double contraction = centralContraction(third);
  if (!(contraction < 1)) { puts("FAIL: central box"); return 1; }
  if (part == 0) printf("lam0 in [%.16f, %.16f], central contraction %.4f\n", LAM0.lo, LAM0.hi, contraction);

  // 2 x 2^12 = 8192 starting boxes, dealt out to the parts
  std::vector<Box> stack;
  for (int s = 0; s < 2; s++) {
    Box b;
    b.q[0] = b.q[1] = {W_MIN, W_MAX};
    b.q[2] = s ? Interval(0, C0_MAX) : Interval(C0_MIN, 0);
    b.q[3] = {C1_MIN, C1_MAX};
    stack.push_back(b);
  }
  auto halves = [](const Box& b, int i) {
    double m = (b.q[i].lo + b.q[i].hi) / 2;
    std::pair<Box, Box> r(b, b);
    r.first.q[i].hi = m; r.second.q[i].lo = m;
    return r;
  };
  for (int it = 0; it < 12; it++) {
    std::vector<Box> next;
    for (const Box& b : stack) { auto h = halves(b, it % 4); next.push_back(h.first); next.push_back(h.second); }
    stack.swap(next);
  }
  std::vector<Box> mine;
  for (size_t i = 0; i < stack.size(); i++) if (int(i * 7919 % 8192 % parts) == part) mine.push_back(stack[i]);
  stack.swap(mine);

  long count[VERDICTS] = {0}, boxes = 0;
  while (!stack.empty() && boxes < limit) {
    Box b = stack.back();
    stack.pop_back();
    boxes++;
    const double scale[4] = {4, 4, 1, 1};
    double width = 0;
    int widest = 0;
    for (int i = 0; i < 4; i++) { double x = (b.q[i].hi - b.q[i].lo) * scale[i]; if (x > width) { width = x; widest = i; } }
    Verdict v = examine(b, third);
    count[v]++;
    if (v == SHRUNK) stack.push_back(b);
    if (v == SPLIT || v == SPLIT_UNDEFINED) { auto h = halves(b, widest); stack.push_back(h.first); stack.push_back(h.second); }
  }
  printf("part %d/%d: boxes %ld, discarded: domain %ld vertex %ld value %ld equations %ld central %ld; left %zu: %s\n", part, parts, boxes, count[DOMAIN_],
         count[VERTEX], count[VALUE], count[EQUATIONS], count[CENTRAL], stack.size(), stack.empty() ? "DONE" : "UNFINISHED");
  return stack.empty() ? 0 : 1;
}
