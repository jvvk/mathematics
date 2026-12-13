from ratios17 import *
x=fmpz_mod_poly_ctx(17).gen()
for y in ([0,0,0,1,-3],[1,-6,0,-6,0]):
 def jac(k):
  f=form(y);g=form([z+17*int(i==k) for i,z in enumerate(y)])
  ids=[3,4] if not y[0] else [0,1]
  def eval(y,q):
   t=[z+q*int(i==k) for i,z in enumerate(y)]
   return [val(form(t,0),t[i]) for i in ids]
  def d(q,D):return [val(form(y,q,D),y[i]) for i in ids]
  print(y,'v',[a//17%17 for a in eval(y,0)],'dx',[(a-b)//17%17 for a,b in zip(eval(y,17),eval(y,0))],'dq',[a%17 for a in d(1,0)],'D',[a%17 for a in d(0,1)])
 jac(4 if not y[0] else 1)
print('poly',(x*x+4*x-2).factor())
