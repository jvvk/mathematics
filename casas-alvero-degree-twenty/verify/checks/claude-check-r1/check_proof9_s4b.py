"""PROOF9 Section 4 leftovers + 5-adic label facts. Claude, 2026-12-12."""
from math import comb
from itertools import product
from p9engine import *
from p9_validate import CASES
exec(open("check_proof9_s1.py").read().split("# centroid sets at 19")[0])   # rebuild the 3159 labels (own code)
def labs(n):
    J = CASES[n]; return [(c0, s) for c0, s in labels if all(s[i - 9] == (1 if c0 else 0) for i in J)]
sv = lambda s, i: s[i - 9]
print("case 33: all labels have s17 != 0:", all(sv(s, 17) != 0 for c, s in labs(33)))
print("case 25: all labels have s14 != 0:", all(sv(s, 14) != 0 for c, s in labs(25)))
print("every case: s15 differs from s9 and s10 (y15 in {0,a}, y9, y10 units):",
      all(sv(s, 15) == 0 and sv(s, 9) != 0 and sv(s, 10) != 0 for n in CASES for c, s in labs(n)))
Fd = Field(1); z = Fd.el(0)
def order_coeff(J, Y, m, k): return E(Fd, m, J, Y).c[k]
T = lambda m, a: Ser(Fd, m, [z, Fd.el(a)])
# case 3 (J = 9,10,12,13): y11 = y18 = 0; 17 alone at order 2, then 16 alone at order 3
print("case 3: order-2 coeff of Y17=q:", order_coeff(CASES[3], {17: T(3, 1)}, 3, 2), "; order-1:", order_coeff(CASES[3], {17: T(3, 1)}, 3, 1))
print("case 3: order-3 coeff of Y16=q:", order_coeff(CASES[3], {16: T(4, 1)}, 4, 3), "; orders 1,2:", [order_coeff(CASES[3], {16: T(4, 1)}, 4, k) for k in (1, 2)])
# case 25 (J = 9,10,12,13,16,18): y11 = y15 = y17 = 0; 14 alone at order 2
print("case 25: order-2 coeff of Y14=q:", order_coeff(CASES[25], {14: T(3, 1)}, 3, 2), "; order-1:", order_coeff(CASES[25], {14: T(3, 1)}, 3, 1))
# is it 'alone'? other free indices 11,15,17 are zero; K \ J = 11,14,15,17
print("case 25 K\\J:", [i for i in range(9, 19) if i not in CASES[25]])
print("case 3 K\\J:", [i for i in range(9, 19) if i not in CASES[3]])
