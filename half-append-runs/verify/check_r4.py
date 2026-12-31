import sys
if not __debug__:
    sys.exit("run without -O: the checks are assert statements")
from fractions import Fraction as F
from small import lengths,greedy
from collections import Counter
D=lengths(6000)
L=3
word='001'
r={-1:0}
rec=[]
for n,d in enumerate(D[1:]):
    j=list(greedy(d-1,D))[-1]
    r[n]=r[j]+1
    if r[n]>len(rec):
        rec.append(n)
        print('height',r[n],'step',n,'parent',j,'position',L-1 if n<100 else str(len(str(L-1)))+' digits')
    if n<=30:
        word+=word[L//2:]
        assert word[L-1:L+r[n]]=='1'*r[n]+'0'
    L+=d
print('direct join tests through 30 passed')
print('counts', [Counter(r.values())[i] for i in range(1,7)])
assert rec==[0,1,2,5,22,2946]
# Measure the gaps between ones in the beta expansion
t=1
ones=[]
for i in range(1,100001):
    e,t=divmod(3*t,1<<i)
    if e:ones.append(i)
print('beta digits through 100000, ones',len(ones),'max completed gap',max(b-a for a,b in zip(ones,ones[1:])))
# The family of nearby rules, all floors computed exactly
for v in range(18240,18261,5):
    y=2*v
    den=10000
    ds=[1]
    parents=[]
    for n in range(3001):
        L=y//den
        y*=3
        den*=2
        d=y//den-L
        assert ds[-1]<d<=2*ds[-1]
        parents.append(list(greedy(d-1,ds))[-1])
        ds.append(d)
    print('C',F(v,10000),'largest parent',max(parents),'distinct',len(set(parents)),'hits of 5',parents.count(5))
L=3
for n in range(50):
    L+=(L+1)//2
assert F(1824,1000)<L*F(2,3)**50/2<(L+1)*F(2,3)**50/2<F(1826,1000)
print('C* interval from step 50',float(L*F(2,3)**50/2),float((L+1)*F(2,3)**50/2))
s,S=F('1.41421'),F('1.41422')
l,U=F('1.84775'),F('1.84777')
assert s*s<2<S*S and l*l<2+s and U*U>2+S
a=F('.58496')
assert 3**100000>2**158496 and 3**1000<2**1585
assert a/(1+a)>F('.36906') and a/(1-a)>F('1.4')
assert 3**2946>(2**30+4)*2**(2946+51)
assert 3**58>2**58*(10*(2**30+2946)+4)
assert 3**2826>2**(2826+51)
assert 2**28-10>F('.99')*(2**28+2888)
assert 3**250>2**(250+100)
assert 1+F('.85')*S<F('2.203')
assert (2+S*F('1.46'))/l < 1+F('.85')*s
assert (2+s*F('1.4'))/U>F('2.15')
assert F('3.79')*F('2.09')>F('1.05')*F('2.203')*U**2
assert F('1.99')*F('2.15')>F('1.05')*F('2.203')*U
assert F('3.79')*F('.369')<F('1.4')-F('.00001')
assert F('3.79')*F('.83')<F('3.16')
assert F('1.95')*F('.70')<F('1.369')
assert 1+F('.70')*s>F('1.989')
assert F('1.95')*F('1.989')>F('2.09')*U
for x in (F('.70'),F('.85')):
    assert (1+x)*(1+F('.85')*s)>U*(1+S*x)
    assert F('.4')<=x/(1+x)<F('.46')
    assert 1+x+s*2*x>U*(1+S*x)
assert 1-F('.631')/F('1.58')**5>F('.89')
assert 11*F('.24')*(1+F('.7')*s)>F('1.05')*U*F('2.203')
def log_bounds(x):
    t=F(x-1,x+1)
    lo=2*sum(t**(2*i+1)/(2*i+1) for i in range(100))
    return lo,lo+2*t**201/(201*(1-t*t))
log_beta_lo=log_bounds(F(3,2))[0]/log_bounds(10)[1]
assert (2**30+2946)*log_beta_lo>189077068
lambda_lo=F('1.847759065')
assert (lambda_lo**2-2)**2<2
assert F('1.05')*(2**30+2888)*lambda_lo*log_beta_lo>366837290
print('rational checks passed')
