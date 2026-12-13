exec(open('r10.py').read().split('for g,e in')[0])
def corr(J):
 b={19:-1,20:1}
 for k in reversed(K):b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21)) if k in J else 0
 def h(z,u):return -132*u+66-55*u*z+15*z**2
 def h1(z):
  a=-55*9**2
  return b[11]*pow(b[10],-1,19)*((12*a+220)+5*a*z+5*z**3)
 def delta(z):return h1(z)-h1(1)*z**11+h(1,9)*z**11*(z-1)
 du=-delta(9)*pow(int(H(x,x).derivative()(9)),-1,19)%19
 poly=delta(x)+du*(H(x,10)-H(x,9))
 dv=-int(poly.derivative()(1))*pow(int(H(x,9).compose(x+1)[2]),-1,19)%19
 return du,dv
def error(J,Y,n):
 b={19:P([-1]),20:P.one()}
 for k in reversed(K):
  y=P.one() if k in J else Y.get(k,P.zero())
  b[k]=-sum(C(20-k,i-k)*b[i]*y.pow_trunc(i-k,n) for i in range(k+1,21)).truncate(n)
 return sum((C(20,i)//19)*b[i] for i in K)-1
F=fq_default_ctx(19,15,'a');P=fq_default_poly_ctx(F);q=P.gen()
R=[F.zero()]+[a for a,b in H(q,9).roots()]
for i,vec,k,d in [(1,{9:9,11:9,18:9,17:0},16,3),(7,{9:9,11:0,15:1,18:0},14,2),(7,{9:9,11:1,15:1,18:9},14,2),(8,{9:9,11:9,16:9,15:1},14,3),(14,{9:9,12:0,15:9,17:1},None,2),(14,{9:9,12:1,15:0,17:1},None,2)]:
 J=Js[i];u,v=corr(J);print(i,u,v)
 V=[t for c,t in S if all(t[a-8]==c for a in J)]
 double=[]
 for bits in product(*[[0,1] if a==1 else [0] for a in vec.values()]):
  Y={8:q,**{j:(9*q+u*q*q if a==9 else a*q+bit*v*q*q) for (j,a),bit in zip(vec.items(),bits)}}
  if not ok(Y,V):continue
  for t in R if k else [F.zero()]:
   if error(J,{**Y,k:q*t},d+1)==0: print('higher',i,bits,t)
for s in [9,1]:
 y={8:q,9:9*q+9*q**2,15:9*q+9*q**2,17:q+16*q**2}
 b={19:P([-1]),20:P.one()}
 for k in reversed(K):
  z=P.one() if k in J else y.get(k,P.zero())
  b[k]=-sum(C(20-k,i-k)*b[i]*z.pow_trunc(i-k,6) for i in range(k+1,21)).truncate(6)
 def G(z):return sum(C(20,i)//19*b[i]*(q*z)**(i-8) for i in K)
 def B(z):return G(z)*(20-q)-G(P.one())*z**11*(20-q*z)
 t=P([9,9]) if s==9 else P([1,16])
 def res(z):
  w=B(z)
  if s==1:w=w//(z-1)
  return w.truncate(5)
 print(res(t),res(t+q*q))
 if s==9:du=-res(t)[4]/(res(t+q*q)-res(t))[4]
 else:dv=-res(t)[4]/(res(t+q*q)-res(t))[4]
print(du,dv,error(J,{8:q,9:y[9]+q**3*du,15:y[15]+q**3*du,17:y[17]+q**3*dv},4))
