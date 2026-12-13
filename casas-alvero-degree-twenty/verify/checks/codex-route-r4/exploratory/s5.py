from probe import *
from flint import *
J=Js[5]
def gen():
 for i,j,k in product(range(2),repeat=3):
  a=13*i+15*j+18*k-1
  b=17*i+18*j+3*k
  print(i,j,k,'g/14',a%19,'E',b%19)
  def ev(n):
   b={19:-1,20:1}
   for m in range(18,6,-1):
    b[m]=-sum(C(20-m,l-m)*b[l] for l in range(m+1,21)) if m in J else -C(20-m,16-m)*b[16] if m==n else 0
   return b[7],sum(C(20,m)//19*b[m] for m in range(7,19))-1
  v,w=ev(0)
  print([((ev(n)[0]-v)%19,(ev(n)[1]-w)%19,((ev(n)[1]-w)*a-(ev(n)[0]-v)*b)%19) for n in (14,13,12,11)],(v//19%19,w//19%19,(w//19*a-v//19*b)%19))
gen()
for c,t in labels(7):
 if all(t[k-7]==c for k in J) and t[2]==t[8]==t[11]:
  print('equal',c,t);break
