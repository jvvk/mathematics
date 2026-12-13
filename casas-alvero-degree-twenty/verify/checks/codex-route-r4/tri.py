from orbits import *
def triple(P,w):
 # eliminate z=(y-15w-3x)/2. exclude x=w via bivariate gcd, then test separately.
 X=P.context().gen();R=P.context()
 def rem(P1,Q,M):
  p=P1.copy() if False else list(P1)
  for i in range(len(p)-1,len(Q)-2,-1):
   a=p[i]
   for j,b in enumerate(Q[:-1]):p[i-len(Q)+1+j]-=a*b
   p.pop()
   if p:p[-1]%=M
  return [a%M for a in p]
 def unit(M,p,q):
  if M.degree()==0:return True
  while q:
   while q and q[-1]==0:q.pop()
   if not q:return False
   g=M.gcd(q[-1])
   if g.degree():
    return all(unit(m,[a%m for a in p],[a%m for a in q]) for m in [g,M//g])
   if len(q)==1:return True
   v=q[-1].inverse_mod(M)
   q=[a*v%M for a in q]
   p,q=q,rem(p,q,M)
  return False
 if P.gcd(P.compose((X-18*w)*10))!=X-w:return False
 t=P.compose(10*X)
 a=-15*w-3*X
 q=[sum(C(j,i)*t[j]*a**(j-i) for j in range(i,14)) for i in range(14)]
 p=[R([c]) for c in P.coeffs()]
 M=P//(X-w)
 return unit(M,p,[a%M for a in q])
def generic(F,y,T,e):
 P=T.context();x=P.gen();A=(T*x).monic();w=y[10];v=y[9]
 if T.degree()!=12 or not A.is_squarefree() or F.degree()<3:return False
 # 4: w+2x-3y=0. 10: 9w+3x+7y=0
 for i,k,l in [(4,1,2),(10,9,3)]:
  B=A.gcd(A.compose((k*w+l*x)/(k+l)))
  if B!=x-w:
   from direct import ext
   assert B.degree()==2 and B(w)==0
   z=-(B//(x-w))[0];assert z!=w
   ext(F,y,T,i,z,(k*w+l*z)/(k+l))
 # case 4: 5(v-w)^2+10(x-w)^2-2(y-w)^2
 # case 10: 7(v-w)^2+12(x-w)^2
 M=A.compose(x+w)
 even=P(M.coeffs()[::2]);odd=P(M.coeffs()[1::2])
 S=even**2-x*odd**2
 B=A.gcd(S.compose((5*(v-w)**2+10*(x-w)**2)/2))
 if v!=w:
  if B.degree()!=0 or A(2*w-v)==0:print('quad',F.degree(),B.degree());return False
 else:
  if B!=x-w:print('diagonal',F.degree());return False
 if F.degree() not in (9,11) and not triple(A,w):print('triple',F.degree());return False
 return True
def data():
 for seq in patterns():
  out=open('rur'+''.join(map(str,seq))+'.txt').read()
  yield from gen(seq,out)
if __name__=='__main__':
 for F,y,T,e in data():
  if F.degree()<3:continue
  print(F.degree(),generic(F,y,T,e),y[9]==y[10],y[8]==y[10])
