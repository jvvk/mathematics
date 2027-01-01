"""Independent check of cubic round 2 (Theorems A, B): Cayley graphs Cay(G,{a,b,b^-1}) built directly from group
elements, CP-SAT AddCircuit, returned cycle walk-checked. Groups: A5 x M (M = 1, C2, C3, C6, S3, A4, L_2), the SL(2,5)
example (F1 x L~_2)/<(-I,c^2)>, and SL(2,5) x C3 control (no index-6 subgroup: outside Theorem A)."""
import itertools, random, sys, os
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'claude-r1'))
from cay_sat import ham, generated

def pmul(p,q): return tuple(p[q[i]] for i in range(len(q)))          # p after q
def perms(n, even=True):
    out=[]
    for p in itertools.permutations(range(n)):
        inv=sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j])
        if not even or inv%2==0: out.append(p)
    return out
A5=perms(5); A4=perms(4); S3=perms(3,even=False)
def cyc(k): return [((i,),k) for i in range(k)]
# generic direct product of components; each component = (elements, mul, e)
def comp_perm(els): return (els, pmul, els[0] if els[0]==tuple(range(len(els[0]))) else tuple(range(len(els[0]))))
def comp_cyc(k): return (list(range(k)), lambda x,y:(x+y)%k, 0)
def comp_L(q, cord):       # D=(Z/q)^2 x| (<c> x <h>), |c| = cord (2 or 4) acting by -1, h by R
    def R(v): return (v[1]%q, (-v[0]-v[1])%q)
    def act(c,h,v):
        for _ in range(h): v=R(v)
        return ((-1)**c*v[0]%q, (-1)**c*v[1]%q)
    els=[(v0,v1,c,h) for v0 in range(q) for v1 in range(q) for c in range(cord) for h in range(3)]
    def mul(x,y):
        w=act(x[2],x[3],(y[0],y[1]))
        return ((x[0]+w[0])%q,(x[1]+w[1])%q,(x[2]+y[2])%cord,(x[3]+y[3])%3)
    return (els, mul, (0,0,0,0))
def sl25():
    els=[]
    for a,b,c,d in itertools.product(range(5),repeat=4):
        if (a*d-b*c)%5==1: els.append((a,b,c,d))
    mul=lambda x,y:((x[0]*y[0]+x[1]*y[2])%5,(x[0]*y[1]+x[1]*y[3])%5,(x[2]*y[0]+x[3]*y[2])%5,(x[2]*y[1]+x[3]*y[3])%5)
    return (els, mul, (1,0,0,1))
def product(*comps):
    els=list(itertools.product(*[c[0] for c in comps]))
    def mul(x,y): return tuple(c[1](a,b) for c,a,b in zip(comps,x,y))
    return els, mul, tuple(c[2] for c in comps)
def sl_example(q):
    F=sl25(); L=comp_L(q,4)
    def canon(x):
        M,l=x
        if l[2]>=2: M=tuple((-t)%5 for t in M); l=(l[0],l[1],l[2]-2,l[3])
        return (M,l)
    els=sorted({canon((M,l)) for M in F[0] for l in L[0]})
    mul=lambda x,y: canon((F[1](x[0],y[0]), L[1](x[1],y[1])))
    return els, mul, ((1,0,0,1),(0,0,0,0))

def order(x,mul,e):
    k,y=1,x
    while y!=e: y=mul(y,x); k+=1
    return k
def run(name, G, mode, n_rand=6, rnd=random.Random(3)):
    els,mul,e=G; n=len(els)
    inv=[x for x in els if x!=e and mul(x,x)==e]
    tri=[x for x in els if x!=e and mul(x,mul(x,x))==e]
    res={}; gen=0; tries=0
    if mode=='exhaustive':
        pairs=((a,b) for a in inv for b in tri)
    else:
        pairs=iter(lambda:(rnd.choice(inv),rnd.choice(tri)),None)
    for a,b in pairs:
        tries+=1
        if mode!='exhaustive' and (gen>=n_rand or tries>20000): break
        if not generated([a,b],mul,e,n): continue
        gen+=1; r=ham(els,mul,a,b); res[r]=res.get(r,0)+1
    print(f"{name:28s} |G|={n:5d} {mode:10s} generating pairs {gen:4d} tries {tries:6d} {res}", flush=True)

if __name__=='__main__':
    P5=comp_perm(A5); P4=comp_perm(A4); P3=comp_perm(S3)
    run('A5', product(P5), 'exhaustive')
    run('A5 x C2', product(P5,comp_cyc(2)), 'exhaustive')
    run('A5 x C3', product(P5,comp_cyc(3)), 'random', 12)
    run('A5 x C6', product(P5,comp_cyc(6)), 'random', 12)
    run('A5 x S3', product(P5,P3), 'random', 12)
    run('A5 x A4', product(P5,P4), 'random', 8)
    run('A5 x L_2 (q=2, ord 1440)', product(P5,comp_L(2,2)), 'random', 6)
    run('(SL25 x L~_2)/Z (ord 2880)', sl_example(2), 'random', 6)
    run('SL25 x C3 (control)', product(sl25(),comp_cyc(3)), 'random', 6)
