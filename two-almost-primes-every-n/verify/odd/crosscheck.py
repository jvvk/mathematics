if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
"""Redundant checks. The half-line calculation here uses a different grid,
fixed switch endpoint, coarser D, integer ceiling operations and no C++."""
from fractions import Fraction as R
from pathlib import Path
Q=10**12
M=Path('middle.out').read_text().splitlines()
def up(n,d):return -(-n//d)
# All edge points in sixteenths
t=29*16
gaps=[]
for line in M[:-1]:
 a=line.split()
 assert int(a[0].split('=')[1])==t*1000//16
 S,D,E,T,W,C,margin=map(int,a[-7:])
 assert S-D-E-W-C==margin>0
 z=int(a[1].split('=')[1])
 assert 3*Q<z<t*Q//(16*8)
 gaps.append((margin,t))
 t+=next(s for e,s in [(76,1),(110,2),(190,4),(210,2),(240,4),(400,8)] if t<16*e)
assert t==400*16
print('middle',len(gaps),'minimum and location in sixteenths',min(gaps))
T=Path('tail.out').read_text().splitlines()
t=400
for line in T[:-1]:
 a=line.split()
 x,y=map(int,a[:2])
 assert x==t and x<=y and (x<y or x==80000)
 S,D,W,net=map(int,a[-4:])
 assert 0<net<=S-D-W-200<=net+2
 t=y
assert t==80000
print('tail coverage checked')
# Alternative half-line test, section 11
def lg(n,d):
 # log(n/d) with ratio between 1 and 3, t <= 1/2.
 assert d<=n<=3*d
 u=up(Q*(n-d),n+d)
 p=u;v=0
 for j in range(1,41,2):
  v+=up(2*p,j);p=up(p*u*u,Q**2)
 return v+1   # Q*2*(1/2)^41/(41*(1-1/4))<1
alpha=98*Q//1000
beta=(Q-alpha)//3
def f(v):
 x=Q-v
 if x<=2*beta:return 0
 return up(Q*lg(x-beta,beta)*(3 if v<beta+Q//160000 else 2),6*x)
dx=Q//25000
p=sum(up(f(v)*dx,v) for v in range(alpha,Q-2*beta,dx))+up(f(alpha)*26,100000)
T=up(p*100001,100000)+Q//100000
print('upper switched before sieve',T)
n=16000;H=Q//n
def initial(L,main):
 a=n*L//1000+1
 return [1]*a+[10**30]*(n//2+1-a), [1]*a+[main]*(n//2+1-a)
def batches(s,e):
 while s<e:
  t=min(s+Q//12000,s+s//24,e)
  shift=up(t*100027,H*100000)
  # ratio upper, scale Q
  c=up(Q*(1000001*t-1000000*s),1000000*s)
  yield shift,c
  s=t
def update(a,main,sh,c):
 # preserve all finite values, no clipping of the high-side errors
 hi,lo=a
 for i in range(n//2,-1,-1):
  j=i+sh
  u=hi[i];l=lo[i]
  hi[i]=u+up(c*(u+(lo[j] if j<len(lo) else main)),Q)
  lo[i]=main if j>=len(lo) else min(main,l+up(c*(l+hi[j]),Q))
ordinary=initial(491,Q)
switched=initial(440,T)
for sh,c in batches(Q//5000*100000//100027,alpha):
 update(ordinary,Q,sh,c)
 update(switched,T,sh,c)
stop=145*Q//1000
for sh,c in batches(alpha,stop):update(switched,T,sh,c)
raw=T+switched[0][0]
assert raw<=Q//2
charge=up(raw*alpha,stop)
lower=Q-ordinary[1][0]
D=0
for i in range(alpha//H,up(beta+1+Q//160000,H)):
 D+=up(Q+ordinary[0][i+1],i)
D+=up((Q+ordinary[0][i+1])*55,100000)
gap=lower-up(D,2)-charge-Q//5000
print('independent half-line (1e-12): S D/2 switched gap',lower,up(D,2),charge,gap)
assert gap>0
