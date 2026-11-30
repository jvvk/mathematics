"""Rigorous certificate for f(x,1,z) - f(1,1,z) > 0 on the open rectangle 0 < x < 1, Z0 < z < Z1.

Faces are relatively open convex cells (dim 2, 1 or 0) of the (x, z) plane, given by rational vertices. Stacks are
affine forms a0 + a1 x + a2 z with integer coefficients. On a face, the sign of a form is decided from its vertex values
(relative interior = strict convex combinations of the vertices). If a comparison is undecided on a face, either the
face is split exactly along that line (into the < 0, = 0, > 0 parts), or (for low-weight nodes) the bound takes the
worst of the three branches. Lower bound for sigma = (x,1,z): truncated probability with tail 0; upper bound for
tau = (1,1,z): truncated probability plus (2/3) * (probability still alive), the tail bound proved in
CODEX_ROUTE_full.md eq. (1) (each round eliminates the designated player with prob <= 1/3; alive prob halves).
All arithmetic is exact (integers and Fractions)."""
from fractions import Fraction as F
import sys

PAIRS = ((0, 1), (0, 2), (1, 2))

def val(L, v):  # sign-exact value of affine form L = (a0, a1, a2) at vertex v = (x, z) Fractions
    return L[0] + L[1] * v[0] + L[2] * v[1]

def sign_on(face, L):
    vs = [val(L, v) for v in face[1]]
    pos = any(t > 0 for t in vs); neg = any(t < 0 for t in vs)
    if pos and neg: return None
    if pos: return 1
    if neg: return -1
    return 0

def sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def add(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])

def transitions(s, i, j, sg):
    """outcomes of pair (i,j) given sign sg of s_i - s_j: list of (eliminated player or None, new state)."""
    out = []
    if sg <= 0:  # i poorer or tie; bet s_i
        m = s[i]
    else:
        m = s[j]
    for w, l in ((i, j), (j, i)):
        t = list(s); t[w] = add(t[w], m); t[l] = sub(t[l], m)
        poorer_loses = (sg < 0 and l == i) or (sg > 0 and l == j) or sg == 0
        out.append((l if poorer_loses else None, tuple(t)))
    return out

class Bound:
    def __init__(self, face, lower, theta):
        self.face = face; self.lower = lower; self.theta = theta; self.memo = {}; self.und = {}
    def g(self, s, d, wt):
        """bound on P(player 0 out first) from state s with d rounds left; wt = prob weight of the node (for split choice)."""
        if d == 0: return F(0) if self.lower else F(2, 3)
        key = (s, d)
        if key in self.memo: return self.memo[key]
        tot = F(0)
        for i, j in PAIRS:
            L = sub(s[i], s[j]); sg = sign_on(self.face, L)
            if sg is None:
                if wt >= self.theta:
                    k = L if L[0] > 0 or (L[0] == 0 and (L[1] > 0 or (L[1] == 0 and L[2] > 0))) else (-L[0], -L[1], -L[2])
                    self.und[k] = max(self.und.get(k, F(0)), wt)
                cands = [self.pair_val(s, i, j, sgn, d, wt) for sgn in (-1, 0, 1)]
                tot += min(cands) if self.lower else max(cands)
            else:
                tot += self.pair_val(s, i, j, sg, d, wt)
        r = tot / 6
        self.memo[key] = r
        return r
    def pair_val(self, s, i, j, sg, d, wt):
        v = F(0)
        for el, t in transitions(s, i, j, sg):
            if el is None: v += self.g(t, d - 1, wt / 6)
            elif el == 0: v += 1
        return v

SIGMA = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
TAU = ((1, 0, 0), (1, 0, 0), (0, 0, 1))

def check(face, N, theta):
    bs = Bound(face, True, theta); lo = bs.g(SIGMA, N, F(1))
    bt = Bound(face, False, theta); hi = bt.g(TAU, N, F(1))
    und = dict(bs.und)
    for k, w in bt.und.items(): und[k] = max(und.get(k, F(0)), w)
    return lo - hi, und

# ---- exact splitting of relatively open convex faces ----
def split(face, L):
    dim, vs = face
    vals = [val(L, v) for v in vs]
    if dim == 0: raise ValueError
    if dim == 1:
        a, b = vs; va, vb = vals
        p = (a[0] + (b[0] - a[0]) * va / (va - vb), a[1] + (b[1] - a[1]) * va / (va - vb))
        return [(1, [a, p]), (0, [p]), (1, [p, b])]
    # dim 2: polygon in cyclic order
    pos, neg, zero = [], [], []
    n = len(vs)
    for k in range(n):
        v, w = vs[k], vs[(k + 1) % n]; fv, fw = vals[k], vals[(k + 1) % n]
        if fv >= 0: pos.append(v)
        if fv <= 0: neg.append(v)
        if fv == 0: zero.append(v)
        if (fv > 0 and fw < 0) or (fv < 0 and fw > 0):
            p = (v[0] + (w[0] - v[0]) * fv / (fv - fw), v[1] + (w[1] - v[1]) * fv / (fv - fw))
            pos.append(p); neg.append(p); zero.append(p)
    out = []
    for poly in (pos, neg):
        poly = dedup(poly)
        if len(poly) >= 3: out.append((2, poly))
    zero = dedup(zero)
    if len(zero) == 2: out.append((1, zero))
    return out

def dedup(ps):
    out = []
    for p in ps:
        if not out or out[-1] != p: out.append(p)
    if len(out) > 1 and out[0] == out[-1]: out.pop()
    return out
