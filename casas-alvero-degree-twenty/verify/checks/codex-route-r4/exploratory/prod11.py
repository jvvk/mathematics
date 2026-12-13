p='tri.py'
s=open(p).read().replace("  if B!=x-w:print('linear',i,F.degree(),B.degree());return False","""  if B!=x-w:
   from direct import ext
   assert B.degree()==2 and B(w)==0
   z=-(B//(x-w))[0];assert z!=w
   ext(F,y,T,i,z,(k*w+l*z)/(k+l))""").replace(' if not triple(A,w):',' if not triple(A,w):')
open(p,'w').write(s)
p='direct.py'
s=open(p).read().replace("print(A.gcd(S.compose(err(x,dy)/2)).degree())","assert A.gcd(S.compose(err(x,dy)/2)).degree()==0").replace("print(A.gcd(err(x,0)).degree())","assert A.gcd(err(x,0)).degree()==0")
open(p,'w').write(s)
p='third.py'
s=open(p).read().replace(' return sum(c*prod(y[k] for k in m) for m,c in B.items())',''' if sum(c*prod(y[k] for k in m) for m,c in B.items())==0:
  assert y[8]==y[9]==y[10]
  A=collect(Epoly(19,J,[]),{k:10 for k in Y if k!=7})
  assert min(len(m) for m,c in A.items() if c%19)==4
  assert sum(c*prod(y[k] for k in m) for m,c in A.items() if len(m)==4 and c%19)!=0''')
open(p,'w').write(s.split("if __name__")[0])
p='standard.py'
s=open(p).read().replace("print('singular',J,Y,ren);break","raise AssertionError((J,Y,ren))").replace("else:print('pending',J,Y,ren)","else:raise AssertionError((J,Y,ren))")
open(p,'w').write(s)
p='orbits.py'
s=open(p).read().replace("print('noshape',seq,lines[:8]);return","raise AssertionError(seq)").replace('  y={7:', '  y={7:')
open(p,'w').write(s.split("if __name__")[0])
p='casesdeep.py'
s=open(p).read().replace("print(i,L,[(a,b) for a,b in product(R,repeat=2) if L[10]+L[k]*a+L[l]*b==0])","assert len(R)==5 and [(a,b) for a,b in product(R,repeat=2) if L[10]+L[k]*a+L[l]*b==0]==[(1,1)]").replace("print('V',len([t for t in S[i] if t[0]==t[1]==t[3]==t[k-7]==t[l-7] and t[2]==0]))","assert i==10 or not any(t[0]==t[1]==t[3]==t[k-7]==t[l-7] and t[2]==0 for t in S[i])").replace("print(c,E[()]//19%19,[(a,b) for a,b in product(R,repeat=2) if E[()]//19+c*(L[10]+L[k]*a+L[l]*b)==0])","assert c==8 and not any(E[()]//19+c*(L[10]+L[k]*a+L[l]*b)==0 for a,b in product(R,repeat=2))").replace('  print(g(q).gcd(g(1)))','  assert g(q).gcd(g(1))==1')
open(p,'w').write(s)
p='test11.py'
s=open(p).read().replace('for i in (3,4,10):','for i in S:').replace('else:test(Z,i,T.context(),dbl,V,R,D)','''elif Y[7]==0:
     assert i==10 and Z[13]==0 and Z[14]==Z[18]==10 and Z[10]==10
    else:test(Z,i,T.context(),dbl,V,R,D)''')
open(p,'w').write(s.split("if __name__")[0])
