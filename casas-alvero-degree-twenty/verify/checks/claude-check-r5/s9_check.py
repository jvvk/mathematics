"""Independent check of Codex round 5, ROUTE.md Sec 9 (Claude, 2026-12-13).

Claim: a nontrivial degree-8 polynomial over a field of characteristic p meeting all its Hasse derivatives H_1..H_7,
with a root of multiplicity m >= 5 at zero, exists only if p lies in
S = {3,5,7,11,17,23,43,47,149,257,2287,2417,33767,72053}.

Method (not Codex's resultants): f = x^m g, g monic of degree 8 - m, g(0) != 0, one root of g scaled to 1, others
r_2..r_{8-m}. For k < m the root 0 witnesses H_k. For k >= m pick a witness root (0 allowed only for k > m, where
H_k f(0) = a_k). For each assignment form the ideal I in Z[r, t] of the witness equations plus t*prod(r_i) - 1, and
compute I cap Z = (N) by a Groebner basis over the integers (Singular, ring integer). If N != 0 then for p not
dividing N the reduction I + (p) is the unit ideal (Z[r,t]/I is a Z/N-algebra), so no example exists over F_p-bar.
Assert N != 0 for every assignment (N = 0 would mean a characteristic-zero solution, contradicting CA in degree 8),
and collect the primes of all N. Then, for each prime in the union, exhibit a solution over F_p-bar (the reduced
ideal is not the unit ideal), so the list is exact for this test.
"""

import itertools
import subprocess
import sys
from math import comb

import sympy as sp

S_CODEX = {3, 5, 7, 11, 17, 23, 43, 47, 149, 257, 2287, 2417, 33767, 72053}
x = sp.Symbol("x")
MUTANT = sys.argv[1] if len(sys.argv) > 1 else ""


def hasse(f: sp.Expr, k: int) -> sp.Expr:
    p = sp.Poly(f, x)
    if MUTANT == "wrong-binom":  # planted error: binom(i, k) + 1 at k = 6
        return sp.expand(
            sum(
                (comb(i, k) + (k == 6)) * c * x ** (i - k)
                for (i,), c in p.terms()
                if i >= k
            )
        )
    if (
        MUTANT == "ordinary"
    ):  # planted error: ordinary k-th derivative (extra k! factor)
        return sp.expand(sp.diff(f, x, k))
    return sp.expand(
        sum(comb(i, k) * c * x ** (i - k) for (i,), c in p.terms() if i >= k)
    )


def singular(src: str) -> str:
    return subprocess.run(
        ["Singular", "-q"], input=src, capture_output=True, text=True, timeout=600
    ).stdout


def ideal_src(eqs: list, vars_: list[str], ring: str) -> str:
    return (
        f"ring R = {ring},({','.join(vars_)}),dp; option(redSB); ideal I = "
        + ",".join(str(sp.expand(e)).replace("**", "^") for e in eqs)
        + "; ideal G = std(I); "
    )


def run(mutant: str = "") -> set[int]:
    primes: set[int] = set()
    cases: list[tuple] = []
    for m in (5, 6, 7):
        n = 8 - m
        rs = [sp.Integer(1)] + list(sp.symbols(f"r2:{n + 1}"))
        t = sp.Symbol("t")
        f = sp.expand(x**m * sp.prod([x - r for r in rs]))
        if mutant == "drop-sat":
            pass
        choices = []
        for k in range(m, 8):
            opts = list(range(n)) + ([None] if k > m else [])  # None = the root 0
            if mutant == "allow0-at-m" and k == m:
                opts = opts + [None]
            choices.append(opts)
        for asg in itertools.product(*choices):
            eqs = []
            for k, w in zip(range(m, 8), asg):
                Hk = hasse(f, k)
                eqs.append(Hk.subs(x, 0 if w is None else rs[w]))
            if mutant != "drop-sat":
                eqs.append(t * sp.prod(rs[1:]) - 1)
            eqs = [e for e in (sp.expand(e) for e in eqs) if e != 0]
            vars_ = [str(r) for r in rs[1:]] + ["t"]
            out = singular(
                ideal_src(eqs, vars_, "integer")
                + 'int i; for(i=1;i<=size(G);i++){if(deg(G[i])==0){print("N"); print(G[i]);}} print("END"); quit;'
            )
            ns = (
                [int(s.split()[0]) for s in out.split("N\n")[1:]]
                if "N\n" in out
                else []
            )
            N = abs(ns[0]) if ns else 0
            cases.append((m, asg, N, eqs, vars_))
            if N == 0:
                print(
                    f"m={m} assignment {asg}: I cap Z = 0 (characteristic-zero solution?)",
                    flush=True,
                )
                continue
            primes |= set(sp.factorint(N))
    return primes, cases


if __name__ == "__main__":
    mutant = sys.argv[1] if len(sys.argv) > 1 else ""
    primes, cases = run(mutant)
    zero = [c for c in cases if c[2] == 0]
    print(f"assignments: {len(cases)}, with I cap Z = 0: {len(zero)}")
    print("union of primes dividing N:", sorted(primes))
    if mutant:
        print(
            "MUTANT",
            mutant,
            "-> differs from Codex list:",
            primes != S_CODEX or bool(zero),
        )
        sys.exit(1 if (primes != S_CODEX or zero) else 0)  # nonzero = mutant detected
    assert not zero, "an assignment has a characteristic-zero solution"
    # exactness: each prime in the union has a geometric point for some assignment
    for p in sorted(primes):
        hit = None
        for m, asg, N, eqs, vars_ in cases:
            if N % p:
                continue
            out = singular(
                ideal_src(eqs, vars_, str(p))
                + 'print("DIM"); print(dim(G)); print(vdim(G)); quit;'
            )
            d, vd = (int(v) for v in out.split("DIM")[1].split()[:2])
            if d >= 0 and vd != 0:  # dim -1 means unit ideal
                hit = (m, asg, d, vd)
                break
        print(
            f"p = {p}: point over F_p-bar {'found' if hit else 'NOT found'} {hit or ''}",
            flush=True,
        )
        assert hit, f"no geometric point for p = {p}"
    print(
        "union == Codex list:",
        primes == S_CODEX,
        " extra:",
        sorted(primes - S_CODEX),
        " missing:",
        sorted(S_CODEX - primes),
    )
    assert primes == S_CODEX, "union of primes differs from S"
    print("PASS")
