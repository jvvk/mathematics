exec(open("s5.py").read().split("t0 = time.time()")[0])
hc10, D10, _ = Hcoef(10, {8: sp.Integer(1), 9: u})
F = flint.fq_default_ctx(P, 15); gco = [10, 1]
uu = flint.fq_default_poly_ctx(F)([F(c) for c in gco]).roots()[0][0]; Hv = evalH(F, hc10, {u: uu})
J = REST[14][0]; print("J", J, "dists", {k: dist(J, k) for k in range(8, 19) if k not in J})
a = {8: F(1), 9: F(9), 12: F(0), 15: F(9), 17: F(1)}
for L in range(2, 9):
    res = test_leaf(J, 10, F, Hv, 1, a, {}, L)
    print("L =", L, "survivors:", len(res), res[:4]); sys.stdout.flush()
    if not res: break
