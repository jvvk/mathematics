def sub(p,a,b):
 s=open(p).read();assert a in s
 open(p,'w').write(s.replace(a,b))
sub('rur.py',"h+=f'poly T{i}=subst(B,z,{s});B=(B-T{i}) div (z-{s});'","h+=f'poly T{i}=subst(B,z,{s});poly W{i}=B-T{i};B=W{i} div (z-{s});if(W{i}!=B*(z-{s})){{ERROR(\"division\");}}'")
sub('test11.py','     assert i==10 and Z[13]==0 and Z[14]==Z[18]==10 and Z[10]==10','''     if i==10:assert Z[13]==0 and Z[14]==Z[18]==10 and Z[10]==10
     else:
      assert i==3
      a,b,c=[Z[k] for k in (12,15,17)]
      assert a==b and ((a,c) in [(1,0),(0,1)] or (a.frobenius()==c and a!=c and c.frobenius()==a))''')
sub('certpivot.py',"  print(singular(t+'reduce(v^4-3*v^3+9*v^2+3*v-9,I);reduce(u+9*v^3-2*v^2+3*v-1,I);reduce(u-7,I);'))","""  out=singular(t+'reduce(v^4-3*v^3+9*v^2+3*v-9,I);reduce(u+9*v^3-2*v^2+3*v-1,I);reduce(u-7,I);').splitlines()
  assert out[3]=='0' if c=='v' else out[1:3]==['0','0']""")
sub('certpivot.py'," print('q',g(0),g(10))"," assert g(0)==17 and g(10)==10")
sub('high9.py','  def A(t):',"""  for a,c in product(ss,repeat=2):
   if 15+3*a-c==0:assert v==u==11 and a==8 and c==1
  def A(t):""")
sub('high9.py','test()\n' if False else '\ntest()\n','\n')
sub('innerlast.py',"  if er==0:print('pending',z)","  if er==0:assert z==10")
sub('innerlast.py','\ncheck_inner()','\n')
sub('last3.py','\nlast()','\n assert E[5]==5')
sub('d3.py'," print('inside',[(a,b,c) for a,b,c in product(R,repeat=3) if 15+3*a-b+2*c==0])"," assert len(R)==5 and h(F(1)/8)!=0 and [(a,b,c) for a,b,c in product(R,repeat=3) if 15+3*a-b+2*c==0]==[(1,1,1)]")
sub('d3.py'," print('correction',5*(y**4-y**12)+2*x*(y**3-y**12))"," assert (5*(y**4-y**12)+2*x*(y**3-y**12)+16*x**3*(y-y**12)).truncate(4)==0")
sub('d3.py',"  print('E',a,(10+sum(c*prod(Y[k] for k in m) for m,c in D.items() if len(m)==2))+K.zero())","  assert (10+sum(c*prod(Y[k] for k in m) for m,c in D.items() if len(m)==2))+K.zero()!=0")
sub('d3.py',' for a in [K.zero()]',""" R=[K.zero()]+[a for a,e in (x**8-1).roots()]
 assert len(R)==9
 assert [(a,b,c) for a,b,c in product(R,repeat=3) if next((x for x in (a,b,c) if x!=0),0)==1 and 2*a-b+3*c==0]==[(1,K(-1),K(-1))]
 for a in [K.zero()]""")
sub('final11.py',' S={i:S[i] for i in (4,10)}',""" import certpivot,high9,innerlast,last3,d3
 certpivot.tests();high9.test();innerlast.check_inner();last3.last();d3.run()""")
