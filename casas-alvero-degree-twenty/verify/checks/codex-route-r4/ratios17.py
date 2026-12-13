from probe import *
from flint import *
from series import matrixsolve
def patterns17():
 for l in [(1,1,5,5),(1,-2,-2,-2),(-6,0,-6,0),(-6,-6,1,1),(-2,-2,6,6),(-7,-2,-2,-2),(-8,-8,-8,-8),(1,0,1,1)]:
  yield [1,*l]
def parts(y,dbl):
 def rec(z):
  if len(z)==len(y):yield z;return
  i=len(z)
  prev=[j for j in set(z) if y[j]==y[i]]
  for j in prev+([i] if not prev or (len(prev)==1 and y[i] in dbl) else []):yield from rec(z+[j])
 yield from rec([])
def form(y,q=0,D=0,exact=False):
 b={12:1,13:q*12}
 for k in range(11,6,-1):b[k]=-sum(C(20-k,j-k)*b[j]*y[k-7]**(j-k) for j in b)
 return [C(20,k)//17*b[k] for k in range(7,14)]+[0,0,0,-D]
def val(h,z):return sum(c*z**i for i,c in enumerate(h))
def div(h,z):return [sum(c*z**(i-j-1) for i,c in enumerate(h) if i>j) for j in range(len(h)-1)]
def info(y):
 f=form(y);D=sum(f)%17;f[-1]=-D
 return D,[z for z in set(y) if z and val(div(f,z),z)%17==0]
def lin(y,l,d):
 ids=[i for i in sorted(set(l)) if y[i]!=0]
 def ev(a,q,D):
  t=[a[j] for j in l]
  h=form(t,q,D)
  out=[]
  for i in ids:
   out.append(val(h,t[i]))
   h=div(h,t[i])
  return out
 v=ev(y,0,d)
 assert all(c%17==0 for c in v)
 from flint import nmod_mat
 def diff(w):return [(c-a)%17 for c,a in zip(w,v)]
 cols=[diff(ev([z+(17 if i==j else 0) for i,z in enumerate(y)],0,d)) for j in ids[1:]]
 cols=[[(a-b)//17%17 for a,b in zip(ev([z+(17 if i==j else 0) for i,z in enumerate(y)],0,d),v)] for j in ids[1:]]
 cq,cd=diff(ev(y,1,d)),diff(ev(y,0,d+1))
 print(y,l,d,nmod_mat(cols+[cq],17).det(),nmod_mat(cols+[cd],17).det(),nmod_mat(cols+[[c//17%17 for c in v]],17).det())
if __name__=='__main__':
 for y in patterns17():
  d,dbl=info(y)
  for l in parts(y,dbl):lin(y,l,d)
