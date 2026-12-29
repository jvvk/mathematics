"""Small rational checks for the constants and printed enclosures in PROOF.md."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path

def atan_bounds(x):
    a = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(16))
    return a, a + x**33/33

p, P = atan_bounds(F(1,5))
q, Q = atan_bounds(F(1,239))
pi0 = F(float.fromhex('0x1.921fb54442d18p1'))
assert pi0 - F(1,2**51) < 16*p - 4*Q < 16*P - 4*q < pi0 + F(1,2**51)

# Round arguments up by much more than one ulp.
assert 2*F(626,1000)**21 / factorial(21) < F(1e-19)
assert F(1601,1000)**26 / factorial(26) < F(1e-20)
assert F(511,1000)**53 / 53 < F(1e-16)

for n, lower, upper in [(22,'0.49994333','0.49994764'),(26,'0.49994616','0.49994635')]:
    output = Path(f'result{n}.txt').read_text()
    left, right = (F(float.fromhex(z)) for z in output.strip().split('[')[-1][:-1].split(', '))
    assert F(lower) < left < right < F(upper) < F(1,2)
    print(f'L={n}: {lower} < p < {upper}')
