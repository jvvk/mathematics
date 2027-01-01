"""Claude: probe for the middle switch identifications: fit each incoming equation (and Pn) composed with the mapping
as a constant combination of the outgoing equations and Po near k*; prints the fit error (exact => ~1e-30)."""
import sys
import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf
import mid4_switch as S

mp.dps = 40


def probe(i, kv, scale=3e-4, seed=0):
    o, n = i - 1, i
    Mo, Mn = S.mod(o), S.mod(n)
    Zo, eqo, *_r = Mo.system(o)
    Zn, eqn, *_s = Mn.system(n)
    mp_ = S.mapping(i)
    Po, Pn = S.qexpr(i, "o"), S.qexpr(i, "n")
    comp = [sp.sympify(e).subs({z: mp_[z] for z in Zn}, simultaneous=True) for e in list(eqn) + [Pn]]
    basis = list(eqo) + [Po]
    allx = comp + basis
    syms = sorted(set().union(*[sp.sympify(e).free_symbols for e in allx]), key=str)
    fl = [sp.lambdify(syms, e, "mpmath") for e in allx]
    root = Mo.point(mpf(kv), o)
    base = dict(zip(Zo, root))
    base[Mo.k] = mpf(kv)
    rng = np.random.default_rng(seed)
    rows = []
    for _ in range(len(basis) + 6):
        pt = {x: base[x] + mpf(float(rng.normal() * scale)) for x in base}
        rows.append([float(f(*[pt[x] for x in syms])) for f in fl])
    R = np.array(rows)
    nc = len(comp)
    B = R[:, nc:]
    out = []
    for j in range(nc):
        sol, *_ = np.linalg.lstsq(B, R[:, j], rcond=None)
        out.append((j, np.round(sol, 8).tolist(), float(np.abs(B @ sol - R[:, j]).max()), float(np.abs(R[:, j]).max())))
    return out


if __name__ == "__main__":
    for i in map(int, sys.argv[1:]):
        kv = mp.nstr(mpf(S.BR[i]) + mpf("5e-8"), 20)
        for row in probe(i, kv):
            print(i, row, flush=True)


def probe_slice(i, kv, scale=3e-4, seed=0):
    """as probe, but every sample is projected onto Po = 0 (one outgoing unknown solved numerically)."""
    from mpmath import findroot

    o, n = i - 1, i
    Mo, Mn = S.mod(o), S.mod(n)
    Zo, eqo, *_r = Mo.system(o)
    Zn, eqn, *_s = Mn.system(n)
    mp_ = S.mapping(i)
    Po, Pn = S.qexpr(i, "o"), S.qexpr(i, "n")
    comp = [sp.sympify(e).subs({z: mp_[z] for z in Zn}, simultaneous=True) for e in list(eqn) + [Pn]]
    basis = list(eqo)
    allx = comp + basis + [Po]
    syms = sorted(set().union(*[sp.sympify(e).free_symbols for e in allx]), key=str)
    fl = [sp.lambdify(syms, e, "mpmath") for e in allx]
    root = Mo.point(mpf(kv), o)
    base = dict(zip(Zo, root))
    base[Mo.k] = mpf(kv)
    gP = [abs(float(sp.diff(Po, z).subs({**{zz: sp.Float(str(base[zz]), 30) for zz in Zo}, Mo.k: sp.Float(kv, 30)}))) for z in Zo]
    zsol = Zo[int(np.argmax(gP))]
    rng = np.random.default_rng(seed)
    rows = []
    for _ in range(len(basis) + 6):
        pt = {x: base[x] + mpf(float(rng.normal() * scale)) for x in base}
        f = lambda v: fl[-1](*[(v if x == zsol else pt[x]) for x in syms])
        pt[zsol] = findroot(f, pt[zsol])
        rows.append([float(f_(*[pt[x] for x in syms])) for f_ in fl[:-1]])
    R = np.array(rows)
    nc = len(comp)
    B = R[:, nc:]
    out = [("solved", str(zsol))]
    for j in range(nc):
        sol, *_ = np.linalg.lstsq(B, R[:, j], rcond=None)
        out.append((j, np.round(sol, 8).tolist(), float(np.abs(B @ sol - R[:, j]).max()), float(np.abs(R[:, j]).max())))
    return out
