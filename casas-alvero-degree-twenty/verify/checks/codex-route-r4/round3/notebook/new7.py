from pathlib import Path
p=Path('check7.py');s=p.read_text()
s=s.replace('F=fq_default_ctx(19,n,','F=fq_default_ctx(19,lcm(n,2),')
s=s.replace('double=2 if r==9 and u==12 else None','double=2 if r==9 and u==12 else None\n e=2 if double else 1\n X=q;q=X**e')
a=s.index(' def rec(');b=s.index('  # At degree',a)
s=s[:a]+""" def rec(Y,Z,d):
  if not any(a!=0 for a in Y.values()) and len(Y)==19-7-len(J):
   assert sum(C(20,k)*B[k] for k in B)!=0
   return
  if d==19-r:return ('precision',Y)
  if double in Y.values():
   indices=[i for i,a in Y.items() if a==double]
   for bits in product([0,1],repeat=len(indices)-1):
    result=step(Y,d,dict(zip(indices,(0,)+bits)))
    if result:return result
   return
  return step(Y,d,{})
 def step(Y,d,bits):
  Z={i:P([a]) for i,a in Y.items()}
  h0=C(20,7)//19 if r==7 else 7 if r==8 else -8*u-4
  for l in range(1,e*(d-1)+1):
   if r==9 and u!=0:
    f=(8*X+4)*X**12+5*X*X-7*X*X-X-9
    dz=-calc(Z,l+1)[0](Z[8])[l]/(B[r]*f.derivative()(u))
    Z[8]+=X**l*dz
   G,_=calc(Z,l+1)
   for i,a in Y.items():
    if i in fixed or a==0 or i in bits:continue
    hp=F.zero() if r==7 else F(-1) if r==8 else 10*a-7*u
    Z[i]+=X**l*(-G(Z[i])[l]/(B[r]*(hp-12*h0*a**11)))
   if bits and l>=2:
    G,_=calc(Z,l+1)
    for i,bit in bits.items():
     if l==2:
      a=G(Z[i])[2];b=G(Z[i]+X)[2]-a
      assert b!=0
      if a==0:return ('higher-double',Y)
      roots=(b*X**2+a).roots()
      assert len(roots)==2
      Z[i]+=X*roots[bit][0]
     else:
      A=G(Z[i])[l]
      slope=G(Z[i]+X**(l-1))[l]-A
      Z[i]-=X**(l-1)*(A/slope)
   GG,_=calc(Z,l+1)
   assert all(a==0 or not GG(Z[i]) for i,a in Y.items())
  if e==2 and d>1:
   G,err=calc(Z,2*d)
   if err[2*d-1]!=0:return
""" + s[b:]
s=s.replace('calc(z,d+1)[1][d]','calc(z,e*d+1)[1][e*d]')
# Need double coefficients through 2d-2 using G degree 2d-1
s=s.replace('range(1,e*(d-1)+1)','range(1,e*(d-1)+1+bool(bits))')
p.write_text(s)
