"""PROOF8 Section 4: low residues at 19 for r = 10 (pivot 8) and r = 11 (pivots 8, 9). Claude, 2026-12-12."""
from math import comb
import sympy as sp, subprocess
p = 19; A = {i: comb(20, i) // p for i in range(8, 19)}
z, u, v = sp.symbols("z u v")
def Hpoly(r, xs):
    a = {r: sp.Integer(1)}
    for k in range(r - 1, 7, -1):
        a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * xs[k] ** (i - k) for i in range(k + 1, r + 1)))
    h = sp.expand(sum(A[i] * a[i] * z ** (i - 8) for i in range(8, r + 1)))
    D = sp.expand(h.subs(z, 1))
    return sp.expand(h - D * z ** (p - 8)), D, a
H10, D10, _ = Hpoly(10, {8: 1, 9: u})
def m19(e, *g): return sp.Poly(e, *g, domain=sp.ZZ).set_modulus(19).as_expr()
print("r=10 H mod 19:", m19(H10, z, u), "  D:", m19(D10, u))
F = sp.Poly(sp.expand(u * H10.subs(z, u)), u, modulus=19)
print("u*H(u) factors:", F.factor_list())
H11, D11, a11 = Hpoly(11, {8: 1, 9: u, 10: v})
print("r=11 H(z;u,v):", m19(H11, z, u, v))
# solve u H(u) = 0, v H(v) = 0, D != 0 via Singular primary decomposition-free route: triangular decomposition
e1 = sp.expand(u * H11.subs(z, u)); e2 = sp.expand(v * H11.subs(z, v))
src = ("ring R = 19,(v,u),lp; ideal I = " + str(e1).replace("**", "^") + "," + str(e2).replace("**", "^") +
       "; ideal G = std(I); print(vdim(G)); LIB \"primdec.lib\"; list L = minAssGTZ(I); int n; for(n=1;n<=size(L);n++){print(vdim(std(L[n]))); print(L[n]);} quit;")
out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1200).stdout
open("s4a_singular.out", "w").write(out)
print("Singular vdim(I) and minimal associated primes written to s4a_singular.out; first lines:")
print("\n".join(out.splitlines()[:6]))
# later pivot r = 11, j = 9: x8 = 0, x9 = 1, a9 = 0
H11b, D11b, a11b = Hpoly(11, {8: 0, 9: 1, 10: v})
print("r=11 j=9: a9 =", sp.factor(a11b[9]), " -> v = 1/2 = 10 mod 19;  H at v=10:", m19(H11b.subs(v, 10), z), " D:", D11b.subs(v, 10) % 19)
