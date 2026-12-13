"""Auxiliary, not used in the proof: the fixed-x equation of Remark 2.3, by exact elimination in the system of
Lemma 2.1 with x held constant (z = 4t in this file). Prints the determinant of the change of basis and the four
coefficients c_i of the monic fourth-order operator L^4 + sum c_i L^i (L = z d/dz). Minimality is not proved."""
from certificate import *  # Codex wrote this as fixed.py importing verify.py, shipped here as certificate.py
x=S.Symbol('x')
M=connection(x*z,z,1,1)
rows=[S.eye(4)[:1,:]]
for i in range(4):
    rows.append(along(rows[-1],M))
T=S.Matrix.vstack(*rows[:4])
print('det',S.factor(T.det(method='domain-ge')))
c=fac(-rows[4]*T.inv(method="DM"))
for a in c:print(a)
for a in M: assert S.factor(S.denom(a).subs(z,2/(5*x)))!=0
for a in [-324,-20,486]:
    for b in M: assert S.denom(b).subs({z:S.Rational(2,5*a),x:a})!=0
print('no connection pole at 2/(5*x) for these x')
