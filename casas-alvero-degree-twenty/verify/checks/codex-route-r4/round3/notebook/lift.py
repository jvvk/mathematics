def lift(Y,d,A):
 # scale by q, root z; Y[8] or Y[9] = 1
 assert d in [1,2] and (not double or w==0)
 b={20:1,19:-1}
 for k in range(18,10,-1):
  b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if k in J else 0
 L=b[12]*pow(b[11],-1,19)%19
 def corr(z):
  c10=-45*v*v
  c9=-11*c10*u-165*u**3
  c8=-12*c9*w-66*c10*w*w-495*w**4
  def B(z):return -c8+5*c9*z+15*c10*z**2+18*z**4
  return L*(B(z)-B(1)*z**11)+h(1,u,v,w)*z**11*(z-1)
 X=P.gen()
 if v==18 and u==w==1:
  Q=H(X,1,X);assert Q.derivative()(v)==0 and Q.compose(X+v)[2]!=0 and corr(v)!=0
  U=H(X,1,v+1)-T
  change={k:-U(a)/T.derivative()(a) if a else F.zero() for k,a in Y.items()}
  change[10]=F.one()
  print("double",idx,corr(v), sum(c*change[m[0]] for m,c in A.items() if len(m)==1))
  return
 if w!=0:
  assert w==1 and u in [0,1,14,15,16] and v in [1,14,16]
  if u in [0,1] or u==v or v==1:
   # parameter repeated simple roots
   XU=X if u!=1 and u!=0 else u
   XV=X if v!=1 else v
   slope=F.zero()
   if XU==X or XV==X:
    a=u if XU==X else v
    slope=-corr(a)/H(X,XU,XV).derivative()(a)
   du=slope if XU==X else F.zero();dv=slope if XV==X else F.zero()
   dw=F.zero()
 else:
  # w=0; equations divided at w and at 10
  assert u==1 and v==10
  a=(H(X,1,10,X)//X)[1];b1=17*110
  # b9=110v-55, H(W)/W leading (12+5)b9
  c=17*L*(-11*(-45*v*v)-165)
  g=H(v,1,v,X)[1];k=H(X,1,X).derivative()(v) if False else H(X,1,X,0).derivative()(v)
  print('small matrix',a,b1,c,g,k,corr(v))
  du=F.zero();dw=(-c*k+b1*corr(v))/(a*k-b1*g);dv=(-a*corr(v)+g*c)/(a*k-b1*g)
 def slope(z):return -(H(z,u+X*du,v+X*dv,w+X*dw)[1]+corr(z))/T.derivative()(z)
 slopes={i:slope(z) if z!=0 else F.zero() for i,z in Y.items()}
 assert slopes[10]==dv and slopes[9]==du
 options=[[F.zero()]]
 if w==0:
  # roots near 0 have slopes from leading quadratic
  m=110*dv+L*(-11*(-45*v*v)-165)
  poly=12*m*dw+66*(-10*v)*dw**2+5*m*X+15*(-10*v)*X**2
  assert poly(dw)==0
  opts=[F.zero()]+[a for a,e in poly.roots()]
  assert sum(e for a,e in poly.roots())==2
  slopes[8]=dw
  small=[i for i,z in Y.items() if i!=8 and z==0]
  options=[opts]*len(small)
 else:small=[];options=[]
 Q={m:c for m,c in A.items() if len(m)==d+1}
 new=sorted({i for m in Q for i in m if i not in Y})
 for vals in product(*options):
  slopes.update(zip(small,vals))
  change=sum(c*sum(slopes[i]*prod(Y[j] for j in m[:l]+m[l+1:]) for l,i in enumerate(m)) for m,c in A.items() if len(m)==d)
  for t in product(R,repeat=len(new)):
   Z={**Y,**dict(zip(new,t))}
   if change+sum(c*prod(Z[i] for i in m) for m,c in Q.items())==0 and test(Z,V):
    print('EXTRA',idx,d,{i:str(v)[:25] for i,v in Z.items()},vals)
