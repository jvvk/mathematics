"""Independent check of cubic round 5's graph lemma on the smallest covers it covers: dodecahedral voltage graph
(Hamilton polygon 0..19, mate list, formal voltages of Section 3, typed in from round5.md), reduced modulo
L = <m z, (s_i, 2 w_i)> with m = 14 (the minimum allowed) and skews s_i; |X| = 20 * m * 256 = 71,680.
Also checks: face sums opposite on opposite faces, det of the six first face values, K = ker (1,2,2,6,6) mod 8.
Hamiltonicity by own Posa rotation search; the returned cycle is walk-checked edge by edge."""
import random, sys, time
from fractions import Fraction
from itertools import product
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

mate=[10,8,6,19,17,15,2,14,1,13,0,18,16,9,7,5,12,4,11,3]
chordv={0:(0,1,0,0,0,0),1:(0,0,1,0,0,0),2:(0,0,0,1,0,0),3:(0,0,0,0,1,0),4:(0,0,0,0,0,1),5:(0,-1,1,0,0,1),
        7:(0,0,0,1,-1,1),9:(0,0,0,1,0,0),11:(-1,0,-1,1,-1,0),12:(-1,0,0,0,-1,0)}
W=[(-2,1,-1,2,1),(0,0,0,-1,1),(0,1,0,1,0),(0,0,1,1,0),(2,-2,0,-1,0)]
faces=[[0,1,8,9,10],[0,19,3,2,1],[0,10,11,18,19],[1,2,6,7,8],[2,3,4,5,6],[3,19,18,17,4],
       [4,17,16,15,5],[5,15,14,7,6],[7,14,13,9,8],[9,13,12,11,10],[11,12,16,17,18],[12,13,14,15,16]]
opp=[6,11,7,10,9,8,0,2,5,4,3,1]
def vol(x,y):
    """voltage of directed edge x->y"""
    if (y-x)%20==1: return (1,0,0,0,0,0) if x==19 else (0,)*6
    if (x-y)%20==1: return (-1,0,0,0,0,0) if y==19 else (0,)*6
    assert mate[x]==y
    if x<y: return chordv[x]
    return tuple(-c for c in chordv[y])
def add(a,b): return tuple(p+q for p,q in zip(a,b))
def facesum(f):
    s=(0,)*6
    for i in range(5): s=add(s,vol(f[i],f[(i+1)%5]))
    return s
fs=[facesum(f) for f in faces]
assert all(add(fs[i],fs[opp[i]])==(0,)*6 for i in range(12)), "opposite faces not opposite"
def det(M):
    M=[list(map(Fraction,r)) for r in M]; n=len(M); d=Fraction(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return 0
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]; M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return d
print('opposite faces cancel: OK; det first six face values:', det(fs[:6]), '; det W:', det(W))
assert all(sum(a*b for a,b in zip(w,(1,2,2,6,6)))%8==0 for w in W)
# inverse of 2W over Q
def inv(M):
    n=len(M); A=[list(map(Fraction,r))+[Fraction(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i]!=0); A[i],A[p]=A[p],A[i]
        A[i]=[x/A[i][i] for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0: f=A[r][i]; A[r]=[a-f*b for a,b in zip(A[r],A[i])]
    return [r[n:] for r in A]
W2=[[2*c for c in w] for w in W]; W2i=inv(W2)
def build(m,skew):
    def canon(v):
        z,v5=v[0],v[1:]
        c=[sum(Fraction(v5[k])*W2i[k][j] for k in range(5)) for j in range(5)]
        fl=[ (ci.numerator//ci.denominator) for ci in c]
        v5=tuple(v5[j]-sum(fl[i]*W2[i][j] for i in range(5)) for j in range(5))
        z=(z-sum(fl[i]*skew[i] for i in range(5)))%m
        return (z,)+v5
    start=(0,canon((0,)*6)); idx={start:0}; V=[start]; adj=[]
    i=0
    while i<len(V):
        x,v=V[i]; nb=[]
        for y in ((x+1)%20,(x-1)%20,mate[x]):
            w=(y,canon(add(v,vol(x,y))))
            if w not in idx: idx[w]=len(V); V.append(w)
            nb.append(idx[w])
        adj.append(nb); i+=1
    return adj
def posa(adj,r,steps):
    n=len(adj); path=[r.randrange(n)]; pos={path[0]:0}
    for _ in range(steps):
        end=path[-1]
        if len(path)==n and path[0] in adj[end]: return path
        free=[w for w in adj[end] if w not in pos]
        if free: w=r.choice(free); pos[w]=len(path); path.append(w); continue
        if r.random()<0.01: path.reverse(); pos={v:i for i,v in enumerate(path)}; continue
        w=r.choice([w for w in adj[end] if w!=path[-2]]); i=pos[w]
        path[i+1:]=path[i+1:][::-1]
        for k in range(i+1,len(path)): pos[path[k]]=k
    return None
for m,skew in [(14,(0,0,0,0,0)),(14,(3,-5,1,7,2)),(15,(1,2,3,4,5))]:
    t0=time.time(); adj=build(m,skew); n=len(adj)
    assert n==20*m*256 and all(len(set(a))==3 for a in adj)
    res='UNKNOWN'
    for seed in range(6):
        p=posa(adj,random.Random(seed),60_000_000)
        if p:
            assert len(set(p))==n and all(p[(i+1)%n] in adj[p[i]] for i in range(n)); res=f'HAM (seed {seed})'; break
        if time.time()-t0>1500: break
    print(f'm={m} skew={skew} |X|={n}: {res} {time.time()-t0:.0f}s', flush=True)
