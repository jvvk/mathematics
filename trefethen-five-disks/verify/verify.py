"""Check reported margins. The interval sums themselves require running certify.sh."""
if not __debug__:
    raise SystemExit("run without -O: every check here is an assert")
from decimal import Decimal as D, getcontext
from pathlib import Path
import re, sys
getcontext().prec = 65
alt = '--fine' in sys.argv
lower = upper = error = D(0)
for k in range(4):
    name = ('fine'+['A0','A1','B0','C'][k] if alt else 'cert'+str(k))+'.log'
    lines = Path(name).read_text().splitlines()
    assert len(lines) == [128,128,248,177][k]+1
    s = lines[-1]
    print(s)
    assert s.startswith(f'mode {k} ') and ('dry 0' if alt else 'validated') in s
    m = re.search(r'\[([^ ]+) ([^\]]+)\] error ([^ ]+) ',s)
    a,b,e = map(D,m.groups())
    assert 0 < a <= b < D('.1') and 0<e<D('1e-12')
    lower += a-D('1e-16')
    upper += b+D('1e-16')
    error += e+D('1e-20')
tail = 4*D(500)/2**57 + 3*D(1000)/2**64
print('quadrature error <=',error,'tail <=',tail)
lo,hi = lower-error,upper+error+tail
print(lo, '< p <',hi)
assert D('0.05315645653918') < lo <= hi < D('0.05315645653939')
for digits in [10,11,12]:
    a,b=[round(t,digits) for t in (lo,hi)]
    assert a==b
    print(digits,a)
