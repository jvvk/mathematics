from standard import *
def test(Y,i,P,dbl,V,R,D):
 J=Js[i]
 new=sorted(set(range(7,19))-set(J)-set(Y))
 assert all(k+2 in (*J,19) for k in new)
 for vs in product(R,repeat=len(new)):
  Z={**Y,**dict(zip(new,vs))}
  if not any(all(a!=0 or a in dbl or t[k-7]==0 for k,a in Z.items()) and all(a!=b or a in dbl or t[k-7]==t[j-7] for k,a in Z.items() for j,b in Z.items()) for t in V):continue
  # only require quadratic when linear terms merge exactly
  if not dbl and len({str(Z[k]) for (k,),c in [(m,c) for m,c in D.items() if len(m)==1 and c%19]})==1:
   if sum((c%19)*prod(Z[k] for k in m) for m,c in D.items() if len(m)==2)!=0:continue
  check(Z,J,P,dbl)
def seek(F,y,T,S):
 for i in S:
  J=Js[i];D=Epoly(19,J,[])
  V=S[i]
  R=[a for a,e in T.roots() if a!=0]+[F.zero()]
  assert len(R)-int(T(0)!=0)+sum(e-1 for a,e in T.roots())==T.degree()
  dbl=[a for a,e in T.roots() if e>1 or a==0]
  def rec(Y):
   links={k:min(j for j,a in Y.items() if a==b) for k,b in Y.items() if b not in dbl}
   zeros=[k for k,a in Y.items() if a==0 and a not in dbl]
   if not any(all(t[k-7]==0 for k in zeros) and all(t[k-7]==t[v-7] for k,v in links.items()) for t in V):return
   A={m:c%19 for m,c in collect(D,links,zeros).items() if c%19}
   assert A
   d=min(map(len,A));assert d<8
   B={m:c for m,c in A.items() if len(m)==d}
   new=sorted({k for m in B for k in m if k not in Y})
   for vals in product(R,repeat=len(new)):
    Z={**Y,**dict(zip(new,vals))}
    if sum(c*prod(Z[k] for k in m) for m,c in B.items())!=0:continue
    if new:rec(Z)
    elif Y[7]==0:
     if i==10:assert Z[13]==0 and Z[14]==Z[18]==10 and Z[10]==10
     else:
      assert i==3
      a,b,c=[Z[k] for k in (12,15,17)]
      assert a==b and ((a,c) in [(1,0),(0,1)] or (a.frobenius()==c and a!=c and c.frobenius()==a))
    else:test(Z,i,T.context(),dbl,V,R,D)
  rec(y)
