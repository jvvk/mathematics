"""Exact checks of short comparisons in Part VIII that the text does by hand. Rational arithmetic only."""
from itertools import product
from sympy import symbols, Rational as F
from grid_limits import check
r = symbols('r')
# One matching pair, e not the maximum: p = r^2 on [.16,.25]
check(27*r**2*(F(127,120)-r**2)**2 - 4*(F('.8')+2*r**3)**2, F('.4'), F('.5'), 6)
# e the maximum: the two ranges of p
check(27*r*(F('1.17')-r)**2 - 4, F('.16'), F('.25'), 6)
check(27*r*(F(127,120)-r)**2 - 4, F('.23'), F('.25'), 6)
print('one matching pair ok')
# Grid: 0 < z <= y^(5/3), y = r^3, on the ranges of y that occur
for a, b, low in [('.80','.107',F(1,4)), ('.87','.132',F('.32')), ('1.10','.237',F('.53'))]:
    assert F(a)*low - F(b) > 0
    check(r**5 - F(a)*r**3 + F(b), F(1,2), F(2), 12)
print('z <= y^(5/3) ok')
# Transverse triples with |delta_x| >= 1/2, i = k = e = 1
d, h = F('2.3'), F('2.2')
def gap(j, l, f):
    a = [F(1), F(j), F(1), F(l), F(1), F(f)]; M = sum(a)
    P = (M*M - sum(x*x for x in a))/2
    return 3*P/f - 2*d*j - 2*h*l - 3*M/d**2 - F('1.75')*M/h**2
assert min(gap(j, l, F(49,9)) for j, l in product([1,4], repeat=2)) > 0
assert gap(1, 1, 4) > 0 and gap(2, 1, 4) > gap(1, 1, 4) and gap(1, 2, 4) > gap(1, 1, 4)
print('large delta ok')
# Axes without the endpoint T: 5s^2/12 < 3s+3e+2 for 2 <= s <= 8, e >= 1
check(3*r + 5 - F(5,12)*r**2, 2, 8, 6)
print('axes ok')
