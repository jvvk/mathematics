"""Recomputes the numbers printed in paper/note.tex, straight from the definitions in the text."""
import itertools, numpy as np
X=list(itertools.product((0,1),repeat=4)); F=(0,1)
f={1:lambda a,b,c,d:a*b+a*d+b*c,2:lambda a,b,c,d:a*b+a*c+b*c+b*d,3:lambda a,b,c,d:a*b+a*d+b*c+b*d+a+1,4:lambda a,b,c,d:a*c+a*d+b*c+c*d+b}
psi=lambda z:(lambda a,b,c,d:(-1)**(a*b+c*d+z[0]*b+z[1]*a+z[2]*d+z[3]*c))
u={1:lambda a,b,c,d:4*int((a,b,c,d)==(0,)*4),2:psi((0,)*4),3:psi((0,)*4),4:psi((0,1,0,0))}
T=[[sum((-1)**f[i](A,B,x3,D)*u[i]((A+h)%2,(B+k)%2,y3,D) for A in F for B in F for D in F)//4 for x3 in F for y3 in F for h,k in ((0,0),(1,0),(0,1),(1,1))] for i in (1,2,3,4)]
import re
tex=open("../paper/note.tex").read()
P=[[int(t) for t in re.search(rf"T_{i}/4&(.*?)\\\\",tex).group(1).split("&")] for i in (1,2,3,4)]
print("table matches:",T==P,"| sums",[sum(c) for c in zip(*T)])
V=np.array([[int(t) for t in r.strip().rstrip("\\").split("&")] for r in re.search(r"smallmatrix\}\n(.*?)\n\\end",tex,re.S).group(1).split("\n")])
U=np.repeat(np.eye(4,dtype=int),2,axis=0); print("VU=2I:",(V@U==2*np.eye(4)).all())
t=[np.array(v) for v in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(-1,-1,-1,0))]; G=set()
for p in itertools.permutations(range(4)):
    for s in (1,-1):
        for e in (1,-1): G.add(tuple((U@np.array([s*t[p[0]],s*t[p[1]],s*t[p[2]],[0,0,0,e]])@V).ravel()))
M=[np.array(g).reshape(8,8) for g in G]
print("order",len(G),"entries",[int(t) for t in np.unique(M)],"rows",len({tuple(r) for m in M for r in m}),"cols",len({tuple(c) for m in M for c in m.T}),"closed",all(tuple((m@k//2).ravel()) in G for m in M for k in M))
for n in (4,6,8):
    print(n,sorted({(r,k,l) for r in range(2,n) for k in range(1,n) for l in range(1,n) if r*k+l<=n and 2**r>n and np.gcd(l,n)>1}))
