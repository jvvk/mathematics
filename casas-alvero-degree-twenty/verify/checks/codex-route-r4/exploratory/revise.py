p='lin.py'
s=open(p).read().replace('from notebook.f7pairs import pairs,H',open('round3/notebook/f7pairs.py').read().split('if __name__')[0].replace('print(a.gcd(b))','assert a.gcd(b)==x-1').replace('   d=g.degree()','   assert f!=0\n   d=g.degree()'))
s=s.replace('def branches():','def branches(js):').replace(" for F,u,v,e in pairs():"," for j in (8,9):\n  h,e=scaled(19,10,j,7)\n  assert singular(h+gb(e+['a']))=='0' if j==8 else singular(h+gb(e+['a']))=='0'\n for F,u,v,e in pairs():")
s=s.replace("if n>25:","if n>200:\n   from big import large\n   large(F,u,v,T,js)").replace("def search(P,T,Y,i,S):","def search(P,T,Y,J,V):").replace(" J=Js[i];V=S[i]","").replace("else:lift(P,J,Z,d,R,double,V,E)","else:\n    assert d<7\n    print('lift',J,d,F.degree())\n    lift(P,J,Z,d,R,double,V,E)")
s=s.split("if __name__")[0]+"""def middle7(js,S):
 js=[J for J in js if min(J)==10]
 assert len(js)==8
 vs={J:[t for c,t in S if any(t[:3]) and all(t[k-7]==c for k in J)] for J in js}
 for P,T,Y in branches(js):
  for J in js:search(P,T,Y,J,vs[J])
 return js
"""
open(p,'w').write(s)
p='unit.py'
s=open(p).read().replace("    if not d:\n     print('deep',I,Y,B);return","""    if not d:
     assert I==[7,8,9,10,11,12,14,16] and Y=={13:0,15:0}
     from deep import deep
     deep(J);return""").replace("print('hit',I,d,w,Z,sign,B,L,D%17)","raise AssertionError((I,d,w,Z,sign,B,L,D%17))").replace("else:print('lift',I,w,Y,sign,B)","else:raise AssertionError((I,w,Y,sign,B))").replace('  assert a and','  assert 17 in J and 18 in J and a and')
open(p,'w').write(s)
p='deep.py'
s=open(p).read().replace("print('pass',y)","raise AssertionError(y)")
open(p,'w').write(s)
