"""Check 22 part A (Claude 2026-12-13, own code): later pivot 9 at 19, r = 11, q = y9, labels x7 = x8 = 0 (unresolved),
x9 = 1, x10 = 10. H = z^3 (1 + 5z + 13 z^9) mod 19: nine simple nonzero roots and 0 (multiplicity 4 in zH), so a zero label
is unresolved (inner cluster or exact zero). Lowest-form test: free high slots take labels in roots(zH); equal simple
nonzero labels merge (with y9 at 1, with y10 at 10); E's forms F_d (engine.Epoly) after merges; a tuple dies when the
lowest form not identically zero (after merges) is nonzero at the labels; it is a leaf when that form vanishes at the
labels (undecided at scale q). Codex: index 4 none; index 10 (x14, x18, x13) = (10, 10, 0); index 3 (x12, x15, x17) in
{(1,1,0), (0,0,1), (a,a,a^19)}."""

from itertools import product

from engine import Epoly, Field

SETS = {3: [11, 13, 16, 18], 4: [11, 14, 15, 16], 10: [11, 12, 15, 16, 17]}
Fl = Field(10)  # splitting field of H: factors of degree 1, 1, 2, 5
F = Fl.F
Hp = Fl.poly([0, 0, 0, 1, 5] + [0] * 7 + [13])
rts = Hp.roots()
assert sorted(e for _, e in rts) == [1] * 9 + [3]
NZ = [x for x, e in rts if x != 0]
R = [F(0)] + NZ
lab = {7: F(0), 8: F(0), 9: F(1), 10: F(10)}
assert Hp(F(10)) == 0 and Hp(F(1)) == 0


def forms(V, E):
    out = {}
    for mm, c in E.items():
        d = sum(mm)
        if 1 <= d <= 8 and c % 19:
            out.setdefault(d, {})[mm] = c % 19
    return out


for idx, J in SETS.items():
    V, E = Epoly(J, 7)
    Fm = forms(V, E)
    free = [k for k in V if k not in lab]
    leaves, dead = [], 0
    for vals in product(R, repeat=len(free)):
        L = dict(lab)
        L.update(zip(free, vals))
        # merge classes: equal nonzero labels (all nonzero roots simple)
        rep = {}
        for k in sorted(L):
            if L[k] != 0:
                rep[k] = next(j for j in sorted(L) if L[j] == L[k])
            else:
                rep[k] = k
        status = None
        for d in sorted(Fm):
            merged = {}
            for mm, c in Fm[d].items():
                m2 = [0] * len(V)
                for n, e in enumerate(mm):
                    if e:
                        m2[V.index(rep[V[n]])] += e
                merged[tuple(m2)] = (merged.get(tuple(m2), 0) + c) % 19
            merged = {mm: c for mm, c in merged.items() if c}
            if not merged:
                continue
            val = F(0)
            for mm, c in merged.items():
                t = F(c)
                for n, e in enumerate(mm):
                    if e:
                        t *= L[V[n]] ** e
                val += t
            status = ("dead", d) if val != 0 else ("leaf", d)
            break
        if status is None or status[0] == "leaf":
            leaves.append(({k: str(L[k]) for k in free}, status))
        else:
            dead += 1
    print(f"index {idx}: free slots {free}; dead {dead}; leaves {len(leaves)}")
    for l in leaves:
        print("    ", l)
