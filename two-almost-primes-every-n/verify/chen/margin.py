if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from fractions import Fraction as F
def log(x):
 t=(x-1)/(x+1)
 assert 1<x<=4
 return sum(2*t**i/i for i in range(1,81,2))
def up(a,b):return -(-a//b)
H=10000;Q=10**15
def test(d=4835,a=1000,y=3000):
 # bins
 f=F(3562,1000)*a/d*log(F(d-a,a))
 D=T=0
 # p-sum bound via Mertens
 g=[up(Q,max(i,1))+300000 for i in range(5001)]
 # upper bound .0001*108*e^2*h for s>=1
 def sieve(s):
  w=max(F(0),s+F(1,a)-3)
  return F(3563,1000)*(1+w*w/4-w**3/(6*(1+w)))/s+(F(4,1000) if s>=3 else F(72,10000) if s>=F("2.41") else F(108,10000))
 for i in range(a,y):
  D+=up(g[i]*sieve(F(d-i-1,a)),1)
 for i in range(a,H//3+1):
  for j in range(max(i,y),(H-i)//2+1):
   T+=up(g[i]*g[j]*H*(1+(i>=y)),Q*(H-i-j-2))
 D=F(D,2*Q);T=F(T,2*Q)
 S=sieve(F(d,2000))*F(a,2000)*T
 print('f,D,T,S,net units 1e-6',*[int(x*10**6) for x in (f,D,T,S,f-D-S)])
 assert f>F(".9902") and D<F(".6950") and S<F(".2830")
 assert sum(g[a:3335])<13*Q//10 and sum(g[y:4501])<Q//2
test()
assert 4*F(3,5)**81/81<F(1,10**18)
# numerical assertions for final combination
f=F('.9902')-F('.0005')
D=F('.6950')*F('1.002')*F('1.0001')
T=F('.2830')*F('1.0034')*F('1.0001')*F('1.0001')*F('1.002')*F('1.005')
loss=F('1.2')*(F('.002')*F('1.0001')+F('.0001')*F('1.002'))+F('.0004')+F('.0002')+F('.0001')
net=f-D-T-loss
print('rounded net lower bound per million:',net*10**6//1)
assert net>F('.004')
