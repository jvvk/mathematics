"""Optional independent rational checks on the two score rows per block."""
if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from fractions import Fraction as F
data=open("large.out").read().splitlines()
pairs=[list(map(int,line.split())) for line in data[8:-1]]
def up(t):return -(-t.numerator//t.denominator)
Q=10**12
last=12*10**9
assert len(pairs)==490
for i,row in enumerate(pairs):
    l,u,b,B,S,C,L,G=row
    if i%2==0:
        assert 0<l<=last
        if i==488:
            assert u==0 and l==1500*10**9 and b==18000
        else:
            assert u==l*102//100 and b==(1700 if l<40*10**9 else 2200 if l<100*10**9 else 3200)
        last=u
    else:
        assert row[:3]==pairs[i-1][:3] and C==pairs[i-1][5]
    m=F('14.5')+(F('2.1')*10**9/l if i%2 else F('.03')+F('2.11')*10**9/l)
    W=5*Q-up(F(up(m*Q),1)/F('5.2'))
    assert B==W*(Q-12763420909)//Q
    assert L==up(F('.170')*10**9*Q/l)
    assert G==B+S-C-L>31*Q//10000
print('cross-checked grid coverage, base, loss and margin in',len(pairs),'rows')
for full in range(2):
    m=min(row[-1] for row in pairs[full::2])
    print('minimum',('general','full')[full],m)
    assert F(m,Q)*F('.9125')**2*F('7.24')**2*160>4*F('2.4')*F('2.22')
