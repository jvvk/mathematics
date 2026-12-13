p='unit.py'
s=open(p).read().replace("    print('higher',I,d,w,Y,sign,B);return",'''    if not d:
     print('deep',I,Y,B);return
    assert n==10 and w<=20 and w%2==0
    ns=sorted({k for m in B for k in m if k not in Y and k not in U})
    for vs in product(R,repeat=len(ns)):
     Z={**Y,**dict(zip(ns,vs))}
     L=[K.zero(),K.zero(),K.zero()]
     for m,c in B.items():
      L[sum(i in U for i in m)]+=c*prod(sign[i] if i in U else Z[i] for i in m)
     if w==20:L[0]+=(E[()]//17)*pow(4*a,-1,17)
     D=-d*pow(4*a,-1,17)
     if (L[0]+D*L[2])**2==D*L[1]**2:print('hit',I,d,w,Z,sign,B,L,D%17)
    return''')
open(p,'w').write(s)
