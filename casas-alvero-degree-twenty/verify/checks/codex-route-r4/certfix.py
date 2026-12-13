from arithmetic8 import *
from series import series
from flint import fq_default_ctx,fq_default_poly_ctx
def primefield():
 h,e=scaled(19,12)
 h=h.replace(',a)',',s,a)').replace('poly H=h-D','poly H=h-a')
 h+='poly P=z*H;poly G=(subst(P,z,x11+z)-subst(P,z,x11)) div z;\n'
 eq=e+['a-D','subst(G,z,s)','subst(G,z,3*s)']
 L=['0','1','x9','x10','x11','s+x11','3*s+x11']
 for j in range(2,7):
  for i in range(j):
   if i==5:continue # equality of last two follows from s=0, covered separately
   t=L[j]+'-('+L[i]+')'
   src=h+'option(redSB);'+gb(eq+[t])
   for x in ['x9','x10','x11','s']:
    src+=f'reduce(reduce({x}^19-{x},I)^8,I);\n'
   out=singular(src,100).splitlines()
   print(t,out,flush=True)
   assert out[1:]==['0']*4
 g=h+'poly B=H;\n'
 E=['z','a-D']
 for k in L[1:]:
  g+=f'poly T{len(E)}=subst(B,z,{k});poly W{len(E)}=B-T{len(E)};B=W{len(E)} div (z-({k}));if(W{len(E)}!=B*(z-({k}))){{ERROR("division");}}\n'
  E.append(f'T{len(E)}')
 assert singular(g+gb(E),480)=='0'
 print('all six distinct and nonzero excluded')
if __name__=='__main__':primefield()
def tests(p,r,j,extra,conclusions=[]):
 h,e=scaled(p,r,j)
 src=h+gb(e+['a']+extra)
 for c in conclusions:src+=f'reduce(({c})^4,I);\n'
 out=singular(src).splitlines()
 assert out[1:]==['0']*len(conclusions) if conclusions else out==['0'],(p,r,j,extra,out)

def diagonals(p,E):
 # Successively merge 11 with 15 (p=17), or 14 and 18 (p=19)
 links={15:11} if p==17 else {14:11,18:11}
 for k in (10,9,8):
  d=12-k
  M={m:c%p for m,c in collect(E,links).items() if c%p and len(m)<=d}
  a=M[(k,)*d]
  assert M=={(k,)*i+(11,)*(d-i):a*C(d,i)*(-1)**(d-i)%p for i in range(d+1)}
  print('diagonal',p,k,d,a)
  links[k]=11
  head,e=scaled(p,12)
  for i in range(k,11):e.append(f'x{i}-x11' if i>8 else '1-x11')
  assert singular(head+gb(e+['a','subst(diff(z*H,z),z,x11)']))=='0'

def twelve(Js,V5,expansion):
 for p in [17,19]:
  for r in range(9,12):
   for j in range(8,r):tests(p,r,j,['D'])
 tests(19,10,9,[])
 tests(19,11,9,[],['x10-10'])
 tests(19,12,8,["D"],["x11*(x11+1)","x10+x11","x9+3*x11"])
 tests(17,12,8,["D","subst(H,z,0)"])
 tests(17,12,10,["D"],["x11+3"])
 tests(17,12,11,["D"])
 deep19()
 tests(17,12,9,[])
 tests(17,12,8,['subst(diff(z*H,z),z,x11)'])
 tests(17,12,8,['D'],['x9','x11','x10^2+6'])
 tests(17,12,10,['subst(diff(z*H,z),z,x11)'],['x11'])
 tests(17,12,11,['subst(diff(z*H,z),z,1)'])
 for j in [9,10,11]:
  tests(19,12,j,['D'])
  w='1' if j==11 else 'x11'
  h,e=scaled(19,12,j)
  h=h.replace(',a)',',s,a)')
  h+=f'poly P=z*H;poly G=(subst(P,z,{w}+z)-subst(P,z,{w})) div z;\n'
  src=h+gb(e+['a','subst(G,z,s)','subst(G,z,3*s)'])
  if j==10:
   assert singular(src+'reduce(x11^8,I);').splitlines()[1:]==['0']
  else:assert singular(src)=='0'
 print('low homogeneous and later-pivot tests passed')
 J=Js[12];assert J==(12,13,15,16,17)
 E=expansion(J)
 assert {m:c%19 for m,c in E.items() if c%19 and len(m)==1}=={(11,):10,(14,):4,(18,):5}
 diagonals(19,E)
 primefield()
 F=fq_default_ctx(19,1,'t');P=fq_default_poly_ctx(F)
 count=0
 for u,v,w in product(range(19),repeat=3):
  Y={8:1,9:u,10:v,11:w}
  b={12:1}
  for k in range(11,7,-1):b[k]=-sum(C(20-k,j-k)*b[j]*Y[k]**(j-k) for j in range(k+1,13))%19
  a=[C(20,k)//19*b[k]%19 for k in range(8,13)]
  def H(z):return sum(c*z**i for i,c in enumerate(a))-sum(a)*z**11
  if any(i*H(i)%19 for i in [u,v,w]):continue
  T=H(P.gen())
  for s in range(19):
   if s==0:
    if (P.gen()*T).derivative()(w)!=0:continue
   elif any(i*H(i)%19 for i in [w+s,w+3*s]):continue
   count+=1
   print('exception',u,v,w,s,flush=True)
   assert T.degree()==11 and T(0)!=0
   if v==0:continue
   Z={k:F(t) for k,t in Y.items()}
   Z.update({14:F(w+s),18:F(w+3*s)})
   assert not any(series(J,Z,P,2,E))
 assert count==10
 return [12]

def deep19():
 # Exact evaluation with scaled coefficients for J number 12.
 J=(12,13,15,16,17)
 def ev(u,w,q,x,y):
  z={8:1,9:u,10:1,11:w,14:x,18:y}
  b={20:1,19:-1}
  for k in range(18,7,-1):
   b[k]=-sum(C(20-k,j-k)*b[j]*(1 if k in J else z[k]**(j-k)*q**(max(0,j-12)-max(0,k-12))) for j in range(k+1,21))
  def G(t):return sum(C(20,i)//19*b[i]*q**max(0,i-12)*t**(i-8) for i in range(8,19))
  return [G(1),G(u),G(w),G(x) if x else 0,G(y) if y else 0],sum(C(20,i)//19*b[i]*q**max(0,12-i) for i in range(8,19))-1
 roots=[0,1,-1,3,4]
 passing=[]
 for x,y in product(roots,repeat=2):
  z=[3,-1,0,x,y]
  f,c=ev(*z)
  assert all(t%19==0 for t in f+[c])
  jac=[]
  for i in range(3):
   Z=z.copy();Z[i]+=19
   f1,c1=ev(*Z)
   jac.append([(a-b)//19%19 for a,b in zip(f1,f)])
  A,B,D=jac
  assert (A[0]*(B[1]*D[2]-B[2]*D[1])+A[1]*(B[2]*D[0]-B[0]*D[2])+A[2]*(B[0]*D[1]-B[1]*D[0]))%19
  u,w,q=3+8*19,-1+9*19,3*19
  f,c=ev(u,w,q,x,y)
  assert all(a%361==0 for a in f[:3])
  if c%361:continue
  passing.append((x,y))
  i,j,k,r,s,res=(11,7,18,18,0,6) if (x,y)==(4,0) else (11,7,7,9,18,12)
  g,c=ev(u+i*361,w+j*361,q+k*361,x+r*19,y+s*19)
  assert all(a%6859==0 for a in g[:3]) and all(a%361==0 for a in g)
  assert c%6859==361*res
  print('deep',x,y,'error/361',res)
 assert passing==[(4,0),(-1,4)] or passing==[(-1,4),(4,0)]
