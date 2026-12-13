"""Check 21 remaining facts (Claude 2026-12-13): lone squares (index 3: y14^2 at d = 1/2; index 10: y13^2) and the
d = 1 test at index 10: q/19 = -11 B11 / (2 B12) mod 19 and E(0)/19 + (q/19) (9 + 3 x14 + 7 x18) != 0 mod 19 for
x14, x18 in the roots of z h (inner; outer excluded by C1)."""
import flint
from engine import Eint_const, Epoly, Field
SETS = {3: [11, 13, 16, 18], 4: [11, 14, 15, 16], 10: [11, 12, 15, 16, 17]}
for idx, slot in ((3, 14), (10, 13)):
    V, E = Epoly(SETS[idx], 7)
    mm = tuple(2 if V[n] == slot else 0 for n in range(len(V)))
    print(f"index {idx}: coefficient of y{slot}^2 in E = {E.get(mm, 0)} mod 19")
S, B = Eint_const(SETS[10], 7)
qq = (-11 * B[11] * pow(2 * B[12], -1, 19)) % 19
print("index 10 d = 1: B11, B12 mod 19 =", B[11] % 19, B[12] % 19, " q/19 =", qq, " E(0)/19 =", S % 19)
Fl = Field(3); F = Fl.F
ZH = [F(0)] + [x for x, e in Fl.poly([15, 16, 0, 2, 5]).roots()]
bad = [(str(a), str(b)) for a in ZH for b in ZH if F(S % 19) + F(qq) * (F(9) + F(3) * a + F(7) * b) == 0]
print("pairs (x14, x18) cancelling E mod 19^2:", bad)
