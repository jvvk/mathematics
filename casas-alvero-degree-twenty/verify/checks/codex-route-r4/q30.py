from ratios17 import *
def test(y,l):
 ids=sorted(set(i for i in l if y[i]))
 def ev(a,q):
  t=[a[j] for j in l]
  h=form(t,q)
  out=[]
  for i in ids:
   out.append(val(h,t[i]));h=div(h,t[i])
  return out
 v=ev(y,0)
 assert all(c%17==0 for c in v)
 from flint import nmod_mat
 cols=[[(a-b)//17%17 for a,b in zip(ev([z+(17 if i==j else 0) for i,z in enumerate(y)],0),v)] for j in ids[1:]]
 cq=[(a-b)%17 for a,b in zip(ev(y,1),v)]
 det=nmod_mat(cols+[cq],17).det()
 assert int(det)!=0
 q=-nmod_mat(cols+[[c//17%17 for c in v]],17).det()/det
 for j in [30]:
  if int(q)==0:continue
  z=(y[4]+(12-j)/(6*q))
  if val(form(y),int(z))%17==0 or z==0:
   assert y==[1,-7,-2,-2,-2] and int(q)==4 and int(z)==10
