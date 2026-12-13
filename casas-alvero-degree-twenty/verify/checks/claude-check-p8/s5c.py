exec(open("s5.py").read().split("t0 = time.time()")[0])
src_c = open("s4c.py").read()
exec(src_c[src_c.index("hc, Dv, a = Hcoef(11"):src_c.index("t0 = time.time()")])
exec(src_c[src_c.index("def point_in"):src_c.index("for k0, g1, g2 in comps:")])
for k0, g1, g2 in comps:
    if k0 > 1: continue          # all r = 11 pivot-8 leaves came from rational components (s4c.out)
    F0, u0, v0 = point_in(k0, g1, g2)
    if evalH(F0, [Dv], {u: u0, v: v0})[0] == 0: continue
    k1 = splitting(F0, flint.fq_default_poly_ctx(F0), evalH(F0, hc, {u: u0, v: v0}))
    F, uu, vv = point_in(k0 * k1, g1, g2); Hv = evalH(F, hc, {u: uu, v: vv})
    for n, (J, r) in enumerate(REST):
        if n not in (3, 4, 9): continue
        lv, nn = search(J, 11, F, Hv, {8: F(1), 9: uu, 10: vv}, "r11")
        for d, a, w in lv:
            out = None
            for L in range(d + 1, 8):
                res = test_leaf(J, 11, F, Hv, d, a, w, L)
                if not res: out = f"EXCLUDED at order <= {L}"; break
                if any(x[0] != "SURVIVES to order" for x in res): out = res; break
            print("r=11 (u,v)=", (str(uu), str(vv)), "index", n, "d", d, {k: str(x) for k, x in a.items()}, w, "->", out if out else res[:2]); sys.stdout.flush()
