import sys
if not __debug__:
    sys.exit("run without -O: the checks are assert statements")
from fractions import Fraction as F
from small import lengths,greedy
D=lengths(2946)
R={-1:0}
parents={}
for n in range(2947):
    j=list(greedy(D[n+1]-1,D))[-1]
    parents[n]=j
    R[n]=R[j]+1
records=[next(i for i in R if R[i]==k) for k in range(1,7)]
print('record steps',records)
print('record parents',[parents[i] for i in records])
assert records==[0,1,2,5,22,2946]
print('first positions', [sum(D[1:i+1])+2 for i in records[:-1]], 'then digits',len(str(sum(D[1:2947])+2)))
x=1
for i in range(1,2**17+1):
    x*=3
    if x.bit_length()>i: x-=1<<i
print('direct orbit checksum at 2^17',x%1000000007)
# elementary constants
assert 3**1000>2**1584 and 3**1000<2**1585
assert 3**100000>2**158496
# delta > .36906, log_3(100h) <= .00016h for h>=100000
assert F(58496,158496)>F('0.36906')
assert 3**16>100*100000
assert 2**24>100*100000
q=F('.76')
l=1+q
g=F('.3688')
e=F('.00016')
assert F('.36906')-e>g
assert F('.36906')+(1-F('.36906'))*g-e>F('.601')
assert F('.584')-F('.00024')>F('.583')
assert (q+F('.583'))/(1-F('.583'))>l*l
assert q+l*F('.583')+g>l**3*F('.39')
assert q+l*F('.601')+g>l**3*F('.399')
assert q+l*F('.99')+g>l*l*(1-(1-q)*(1-q*q))
assert F('1.583')-F('.24')>F('.75')*l
assert (F('1.583')-F('.24'))*F('1.583')>F('.68')*l*l
assert F('.176')*F('.68')>F('.119')
assert 3**125>10**22*2**125
assert F('.36906')+(1-F('.36906'))*F('.583')-e>F('.61')
assert (2**30+4)*2**(2946+51)<3**2946
assert F('2.584')**2>F('2.585')/F('.415')
assert 1+F('.584')/(2-3*F('.584'))>F('2.5')
print('all constant checks passed')
