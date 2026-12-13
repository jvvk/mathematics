from p9lift import *
Fd = Field(8); z0 = Fd.el
R10 = [Fd.el(0)] + [x for x, e in Fd.roots([-55, 15] + [0] * 8 + [40])]
# case 11 (r=9): q-group {10,12}; Z18 residue -1; 15,17 zero
groups = [([10, 12], z0(1), True), ([18], z0(-1), False)]
cf, err = lift(Fd, 4, 1, CASES[11], groups, 0, 2); print("case 11 Z18 coefs:", cf[1] if cf else err, "(expect 4, ...)")
# case 0 (r=10): q = y9 = y18; Z17 residue 13
groups = [([9, 18], z0(1), True), ([17], z0(13), False)]
cf, err = lift(Fd, 5, 1, CASES[0], groups, 1, 2); print("case 0 Z17 coefs:", cf[1] if cf else err, "(expect 7, ...)")
surv = []
for a in R10:
    gr = groups + ([([16], a, False)] if a != 0 else [])
    cf, err = lift(Fd, 5, 1, CASES[0], gr, 1, 3)
    if cf is None: print("lift fail", a, err); continue
    e = E_after(Fd, 5, 1, CASES[0], gr, cf)
    if all(e.c[k] == 0 for k in range(4)): surv.append(a)
print("case 0 degree-3 survivors (full lift):", surv)
