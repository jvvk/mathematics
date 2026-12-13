from ratios17 import *
from p17m7 import Epoly
E=Epoly(17,[12,13,14,16],[12,13,16])
print([(m,c%17) for m,c in E.items() if len(m)<=3 and c%17])
for y in patterns17():
 d,dbl=info(y)
 if not dbl:continue
 print(y,d,dbl)
 for l in parts(y+[y[-1]],dbl):
  if l[3]==l[5] or y[-1] not in dbl:continue
  # true p17 top (-D)(1-qz)^3 mod 17.
  ids=sorted(set(i for i in l if y[i] if i<5)) if False else sorted(set(i for i in l if i==5 or y[i]))
  A=y+[y[-1]];F=fq_default_ctx(17,1,'t');P=fq_default_poly_ctx(F);x=P.gen()
  def ev(t,q,D):
   Z=[t[k] for k in l]
   h=form(Z,q,D)+[3*D*q]
   out=[]
   for i in ids:
    out.append(val(h,t[i]).truncate(2));h=div(h,t[i])
   return out
  W=[P([z]) for z in A];Q=P.zero() if d==0 else x
  v=ev(W,Q,P([d]))
  assert all(a[0]==0 for a in v)
  cols=[[a[1]-b[1] for a,b in zip(ev([z+(x if i==j else 0) for i,z in enumerate(W)],Q,P([d])),v)] for j in ids[1:]]
  cq=[a[1]-b[1] for a,b in zip(ev(W,x,P([d])),v)]
  cd=[a[1]-b[1] for a,b in zip(ev(W,Q,P([d])+x),v)]
  from series import matrixsolve
  try:
   sol=matrixsolve(list(zip(*(cols+[cd]))),[-a[1]-b for a,b in zip(v,cq)])
   dif=dict(zip(ids,[F.zero()]+sol))
   if d==0:assert sol[-1]!=0
   if l[4]!=l[5]:assert dif[l[4]]!=dif[l[5]]
   elif y[2]==y[4]:
    assert d==16 and y[1]==y[2] and dif[l[3]]!=dif[l[4]]
   print(l,sol[-1],dif[l[4]]-dif[l[5]])
  except Exception:raise
