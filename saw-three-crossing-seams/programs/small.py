"""Exact single-column values for the two boundary conditions."""
from pathlib import Path
from fractions import Fraction
import sys
p=Path(sys.argv[1])
_,q,G=map(int,(p/'params').read_text().split())
x=Fraction(q,1<<64)
b=x*(1+x)/(1-x)
for t in [1,2]:
    lines=(p/f't1-{t}').read_text().splitlines()
    assert len(lines)==G**2+1
    for line in lines:
        w,i,j,d,z=map(int,line.split())
        y=(b-x**(i+1)/(1-x))*x**(j+1) if i else b
        assert (z-y*(1<<57))*(2*d-1)>=0
print(G**2+1,'one-column rational values enclosed')
print('B1',b,float(b),'C1(1,1)',float(x**3/(1-x)))
