"""Vacuity and mutant-falsity check for IG.theorem_2_3 (lean-proofs-436, InvolutionGrothendieck).

Combinatorics (allInvs, theta, linv, Kminus, Kplus) come from Lean #eval of the exact definitions (dump.txt).
Polynomials are built here, independently, in sympy: G from the dominant top w0 by the descent recursion along
EVERY descent edge (so all paths must agree), then checked against each hypothesis and the theorem.
"""
import ast, sys
from collections import defaultdict
import sympy as sp

NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6
b = sp.Symbol('b')
X = sp.symbols('x0:12')

def xs(j, k):
    return X[j] if j == k else X[j] + X[k] + b * X[j] * X[k]

def hrec(a, k):
    h = X[a]
    for t in range(1, k + 1):
        h = h + X[a + t] + b * h * X[a + t]
    return sp.expand(h)

def D(d, f):
    sf = f.subs({X[d]: X[d + 1], X[d + 1]: X[d]}, simultaneous=True)
    num = sp.expand(-b * (X[d] - X[d + 1]) * f + (1 + b * X[d]) * (f - sf))
    q, r = sp.div(sp.Poly(num, X[d]), sp.Poly(X[d] - X[d + 1], X[d]))
    assert r.is_zero, "non-exact division"
    return sp.expand(q.as_expr())

def ev(z, i):
    return z[i - 1] if 1 <= i <= len(z) else 0

def dominant(z, N):
    return not any(ev(z, a) < ev(z, c) < ev(z, bb) for a in range(1, N + 1)
                   for bb in range(a + 1, N + 1) for c in range(bb + 1, N + 1))

def dom_formula(z, N):
    p = sp.Integer(1)
    for i in range(1, N + 1):
        for h in range(1, N + 1):
            if h < ev(z, i) and i < ev(z, h) and h <= i:
                p *= xs(h, i)
    return sp.expand(p)

inv, th, adm, law = defaultdict(dict), {}, [], {}
for line in open(sys.argv[1]):
    t = line.split(' ', 1)
    if t[0] == 'LAW':
        _, N, f, r = line.split(); law[int(N)] = (f, r)
    elif t[0] == 'INV':
        N, rest = t[1].split(' ', 1); z, l = rest.rsplit(' ', 1)
        inv[int(N)][tuple(ast.literal_eval(z))] = int(l)
    elif t[0] == 'TH':
        N, d, rest = t[1].split(' ', 2)
        i = rest.index(']') + 1
        th[(int(N), int(d), tuple(ast.literal_eval(rest[:i])))] = tuple(ast.literal_eval(rest[i:]))
    elif t[0] == 'ADM':
        parts = t[1].split(' ', 2); n, N = int(parts[0]), int(parts[1]); rest = parts[2]
        i = rest.index(']') + 1; y = tuple(ast.literal_eval(rest[:i])); rest = rest[i:].split(' ', 3)
        j, k = int(rest[1]), int(rest[2]); kk = rest[3]
        cut = kk.index(']] ') + 2 if ']] ' in kk else kk.index('] ') + 1
        km = [tuple(v) for v in ast.literal_eval(kk[:cut])]; kp = [tuple(v) for v in ast.literal_eval(kk[cut:])]
        adm.append((n, N, y, j, k, km, kp))

fails = []
def ok(cond, msg):
    if not cond: fails.append(msg)

survivors = defaultdict(lambda: True)   # mutant -> "still consistent with every case" (should end False)
G = {}
for N in range(2, NMAX + 1):
    ok(law[N] == ('true', 'true'), f"FreeLaw/RankLaws false at N={N}")
    w0 = tuple(N - i for i in range(N))
    g = {w0: dom_formula(w0, N)}
    queue, paths = [w0], 0
    while queue:
        v = queue.pop(0)
        for d in range(1, N):
            if ev(v, d + 1) < ev(v, d):           # desc hypothesis: G(theta v) = D_d G(v)
                t = th[(N, d, v)]; new = D(d, g[v]); paths += 1
                if t in g: ok(sp.expand(g[t] - new) == 0, f"desc paths disagree N={N} v={v} d={d}")
                else: g[t] = new; queue.append(t)
    ok(set(g) == set(inv[N]), f"not every involution reached N={N}")
    for z in inv[N]:                             # dom hypothesis on every dominant z
        if dominant(z, N): ok(sp.expand(g[z] - dom_formula(z, N)) == 0, f"dom fails N={N} z={z}")
    for v in inv[N]:                             # derived asc identity, and its mutant (sign)
        for d in range(1, N):
            if ev(v, d) < ev(v, d + 1):
                Dg = D(d, g[v])
                ok(sp.expand(Dg + b * g[v]) == 0, f"asc fails N={N} v={v} d={d}")
                if sp.expand(Dg - b * g[v]) == 0: pass
                else: survivors['asc: D G = +beta G'] = False
    for m in range(1, N):                        # SimpleTransLaw
        z = list(range(1, N + 1)); z[m - 1], z[m] = z[m], z[m - 1]
        ok(sp.expand(g[tuple(z)] - hrec(1, m - 1)) == 0, f"SimpleTransLaw fails N={N} m={m}")
    G[N] = g
    print(f"N={N}: {len(g)} involutions, {paths} descent edges checked", flush=True)

# DChainIdN and its mutants: chainD a k (Fpoly a k) = Hrec a k, for 1 <= a, k + 2 <= N (N <= NMAX).
def chainD(a, k, f):
    for t in range(k): f = D(a + t, f)
    return f
def fpoly(a, k):
    p = X[a]
    for h in range(a + 1, a + k + 1): p *= xs(a, h)
    return sp.expand(p)
for a in (1, 2, 3):
    for k in range(0, NMAX - 1):
        lhs = chainD(a, k, fpoly(a, k))
        ok(sp.expand(lhs - hrec(a, k)) == 0, f"DChainIdN fails a={a} k={k}")
        if sp.expand(lhs - hrec(a, k + 1)) != 0: survivors['dChainIdN: Hrec a (k+1)'] = False
        if sp.expand(lhs - hrec(a + 1, k)) != 0: survivors['dChainIdN: Hrec (a+1) k'] = False
        if sp.expand(D(a + k, lhs) - hrec(a, k)) != 0: survivors['dChainIdN: chainD a (k+1)'] = False

# Theorem 2.3 (transition part) and its statement mutants, on every admissible (n, N, y, j, k).
def S(N, y, T):
    return sum(b ** (inv[N][v] - inv[N][y]) * G[N][v] for v in T)
cases = 0
for (n, N, y, j, k, km, kp) in adm:
    if N > NMAX: continue
    cases += 1
    L, R = S(N, y, km), S(N, y, kp)
    ok(sp.expand((1 + b * xs(j, k)) * L - R) == 0, f"theorem fails n={n} N={N} y={y} j={j} k={k}")
    if sp.expand((1 - b * xs(j, k)) * L - R) != 0: survivors['thm: 1 - beta x_jk'] = False
    if sp.expand((1 + b * xs(j, k)) * R - L) != 0: survivors['thm: Km and Kp swapped'] = False
    if sp.expand(L - (1 + b * xs(j, k)) * R) != 0: survivors['thm: factor on the K+ side'] = False
    # mutant 'stabilises at host n': Admissible n n x j k needs n < n, so it is false for every case.
    if sp.expand((1 + b * xs(j, j)) * L - R) != 0: survivors['thm: x_jj for x_jk'] = False
print(f"theorem checked on {cases} admissible cases, N <= {NMAX}")
for m, s in survivors.items():
    print(("SURVIVES (true on every case!) " if s else "false on some case: ") + m)
print("FAILURES:" if fails else "ALL HYPOTHESES AND THE THEOREM HOLD", *fails[:20], sep="\n")
RC = 1 if fails or any(survivors.values()) else 0

# Independent identity of the real involution Grothendieck polynomials (MMY Prop. 2.8, from [13]):
# sum_z beta^{linv z} G_z = prod_{i<n} (1 + beta x_i)^{n-i}. Confirms G here is MMY's G-hat, not just some G.
for N in range(2, NMAX + 1):
    lhs = sum(b ** inv[N][z] * G[N][z] for z in inv[N])
    rhs = sp.prod([(1 + b * X[i]) ** (N - i) for i in range(1, N)])
    print(f"Prop 2.8 at N={N}:", sp.expand(lhs - rhs) == 0)
sys.exit(RC)
