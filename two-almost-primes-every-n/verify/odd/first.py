if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
"""Alternative calculation on 29 <= x <= 29+1/16 with no modulus grid.
Independent of the C++ outputs. Only the estimates from proof.md are used."""
from fractions import Fraction as R
from math import isqrt
from functools import lru_cache
from itertools import accumulate
F=10**18
def up(x,y=1):return -(-x//y)
def fix(x):return up(F*x)
def mul(x,y):return up(x*y,F)
def div(x,y):return up(x*F,y)
def log2r(x,y=1):
 # lower and upper, 1 <= x/y <= 2^100
 assert y<=x and x<=y<<100
 k=0
 while 2*y<=x:y*=2;k+=1
 t=(x-y)*F//(x+y)
 a=k*693147180559945309
 b=t
 for j in range(1,47,2):a+=2*b//j;b=b*t*t//F**2
 return a,a+250
def exp(x):
 # upper, |x|<=50, error < 1e-16 for negative
 x=R(x); assert abs(x)<=50
 if x<0:
  v=sum((-x)**i/fact[i] for i in range(201))
  return R(F*F//fixfloor(v)+1,F)
 return sum(x**i/fact[i] for i in range(201))+2*x**201/fact[-1]
def fixfloor(v):return v*F//1
fact=[1]
for j in range(1,202):fact.append(fact[-1]*j)
def ceilroot(x):return R(F,isqrt(x*F*F))
def primes(n):
 m=bytearray(n+1)
 for p in range(2,n+1):
  if not m[p]:
   yield p
   for j in range(p*p,n+1,p):m[j]=1
P=list(primes(200000))[1:]
lp={p:log2r(p) for p in P}
x=R(29);end=x+R(1,16)
z=R(lp[23][0],F);y=R('8.643');w=R(1,2);B=end+R('.694')
assert 3*y+z>=end and exp(end-2*y)<200000 and exp(y+w)<200000
delta=R('.069')
head=P[:P.index(23)]
V=R(1)
for p in head:V*=R(p-2,p-1)
# Triangle estimates with a midpoint trapezoid upper sum for I
def integr(v,t,j=1):
 # I=t^-1 int e^-s/(v+s/t)^j. convex, linear interpolation upper
 step=R(1,40)
 decay=up(exp(step*-1)*F)
 cur=F;s=0
 for i in range(641):
  s+=(1 if i in (0,640) else 2)*up(cur/(v+i*step/t)**j)
  cur=mul(cur,decay)
 return (R(s,2*F)*step+exp(R(-16)))/t
A=R('1.5');C=R('1.93')
def amp(v,w):
 m=R(2)/w
 return max(R('2.41')*integr(v,delta),R('6.025')/v,(m+A*A/m)/v)/A
alpha=amp(z-w,1)*exp(delta*w)+amp(y,w)*exp(-delta*(y-z))/3
beta=exp(delta*z)*(R(log2r((1+1/(2*delta)).numerator,(1+1/(2*delta)).denominator)[1],2*F)+1)+exp(delta*w-(z-w)/2)*3/(z-w)
for p in P:
 l,u=[R(a,F) for a in lp[p]]
 if l>z+w:break
 if u<z-w:continue
 beta+=ceilroot(p)*exp(delta*(z-l))*(u-z+w if p<23 else z+w-l)
def hv(i):
 H=A*A*i+(1/w+1000*exp(-y))/y**2
 return H,R('.174')*H+R('.055')*(2/(w*y))**2
H,J=hv(integr(y,2*delta,2))
# Avoid large denominators in repeated evaluations
def rnd(r):return R(fix(r),F)
alpha,beta,H,J,m0=map(rnd,(alpha,beta,H,J,B*exp(delta*(end-z-2*y))))
def cost(k):
 r=k+R('.22');a=alpha*r+beta;s=H*(k+R('.2'))+J;t=H*(k+R('.95'))+J
 return m0*(r*a*s/C+((a+r*alpha)*t+alpha*(t+H/2))/6)
print('price at k=3.5 (ceiling)',up(cost(R('3.5'))))
# Principal calculation. Direct staircase sum with precomputed kernel masses.
H0,J0=hv(1/y);k=R('1.8')
pair=(k*(H0*k+J0)/C+(H0*(k+R('.74'))+J0)/6)/A
b=R('.5')+1/y
mix=(R('.05')*exp(-y/2)*((2/w+2*b+2*(b*b+1/y**2))/6+R('.15')*(2+4*b)+R('.60')/w)+exp(-y)/5)/y**2
er=fix(A*B*(2*mix+exp(-y)*pair))
h=256
M=up(h*(end-2*y-z))
ker=[0]*M
for a,c in enumerate([B,-end-R('.693147')-1,R('.5'),R(1,6),R(1,3)],2):
 u=fix(exp(R(-a,h)));l=u-50
 v=fix(c*(F-(u if c<0 else l))/(F*a))
 for j in range(M):
  ker[j]+=v
  v=mul(v,u if c>0 else l)
assert min(ker)>=0
def G(t):
 if t>=2*w:
  r=(y+t-w/2)/(y+w/2)
  return fix((R(2*log2r(r.numerator,r.denominator)[1],F)+w*w/(12*y*y))/(2*y+t))
 return fix((t**3-2*max(0,t-w)**3)/(6*w*w*y*y))
g=[G(R(j,h)) for j in range(M+1)]
assert all(a<=b or j==255 for j,(a,b) in enumerate(zip(g,g[1:])))
Ttab=[er+up(3*sum(g[i-j]*ker[j] for j in range(i)),2*F) for i in range(M+1)]
def ramp(l):return min(F,max(0,2*(l-int(y*F))))
T=0
for p in P:
 if p<23:continue
 l=lp[p][0]
 if l>=(end-2*y)*F:break
 T+=up(Ttab[up((int((end-2*y)*F)-l)*h,F)]*(3*F-ramp(l)),3*F*p)
# Exact subset expansion for every twist. No polynomial moments or interpolation.
e=exp(-x/2)
@lru_cache(None)
def sw(j,d):
 k=R(log2r(d)[1],2*F)
 logs=[k]
 for p in head[:j]:logs+=[a+R(lp[p][1],2*F) for a in logs]
 hi=lo=fix(e*d*sum(cost(a) for a in logs))
 if j:
  p=head[j-1]
  a,b=sw(j-1,d)
  u,v=sw(j-1,d*p)
  hi=min(hi,a+up(a+v,p-2))
  lo=min(lo,b+up(b+u,p-2))
 return hi,min(T,lo)
print('principal and switch incl errors x1e9',up(T,10**9),up(T+sw(len(head),1)[0],10**9))
# Ordinary recursion at exact integer arguments. e*d*F times cost.
length=[0]+list(accumulate(lp[p][1] for p in head))
e=fix(e)
def ordinary(d,ld):
 @lru_cache(None)
 def rec(j,n,logn):
  cost=5*F+2**j*(192*F//100+up(442*(2*logn+length[j]),400))
  hi=lo=up(e*n*cost,F)
  if j:
   p=head[j-1]
   a,b=rec(j-1,n,logn)
   u,v=rec(j-1,n*p,logn+lp[p][1])
   hi=min(hi,a+up(a+v,p-2))
   lo=min(lo,b+up(b+u,p-2))
  return hi,min(F,lo)
 return rec(len(head),d,ld)
S=F-ordinary(1,0)[1]
D=E=0
for p in P:
 if p<23:continue
 l,u=lp[p]
 if ramp(l)<F:D+=up((F-ramp(l))*(F+ordinary(p,u)[0]),2*F*(p-1))
 a=fix(R(3,2)*B/(V*p*p))
 if p<2000:
  a=min(a,up(F+ordinary(p*p,2*u)[0],p*(p-1)))
  prod=R(1)
  for j in range(7):
   a=min(a,fix(B/V*(prod/(2*p*p)+R(3,2)*3**j*R(e,F)**2)))
   prod*=R(head[j]-2,head[j])
 E+=up(a,2) if u<=y*F else a
# all integers > 200000
E+=fix(R(3,2)*B/(V*200000))
loss=up(10*B*e/V)
gap=S-D-E-loss-T-sw(len(head),1)[0]
print('first window S D/2 E/2 loss gap, 1e-18',S,D,E,loss,gap)
assert gap>0
