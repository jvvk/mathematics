"""Find one animal meeting the literal Lean hypotheses of Theorem 8 and Propositions 9, 10(a), 10(b), 11 (none is vacuous)."""
import random, itertools as I, math
random.seed(1)
J=lambda z:(-z[1],z[0]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1]); det=lambda x,y:x[0]*y[1]-x[1]*y[0]
def nu(z):
    n=z[0]**2+z[1]**2
    if n==0: return math.inf
    k=0
    while n%2==0: n//=2;k+=1
    return k
red=lambda z:(z[0]%5,z[1]%5)
def spans(A):
    return not any(len({(m[0]*x+m[1]*y)%5 for x,y in A})==1 for m in I.product(range(5),repeat=2) if m!=(0,0))
same=lambda x,y: red(x)!=(0,0) and red(y)!=(0,0) and det(x,y)%5==0
def infive(A,z):  # z in 5G; G in Hermite form
    vs=[sub(a,A[0]) for a in A[1:]]; vs=[list(v) for v in vs]
    # first column gcd
    a=None; rest=[]
    vs=[v for v in vs]
    while sum(v[0]!=0 for v in vs)>1:
        nz=sorted([v for v in vs if v[0]],key=lambda v:abs(v[0])); p=nz[0]
        for v in nz[1:]:
            q=v[0]//p[0]; v[0]-=q*p[0]; v[1]-=q*p[1]
    p=next((v for v in vs if v[0]),None); g=0
    for v in vs:
        if v is not p: g=math.gcd(g,v[1])
    if p is None or g==0: return None
    if z[0]%(5*p[0]): return False
    t=z[0]//p[0]; return (z[1]-t*p[1])%(5*g)==0
r=lambda n:(random.randint(-n,n),random.randint(-n,n))
found={}
def rec(k,v): found.setdefault(k,v)
for _ in range(400000):
    if len(found)==5: break
    p=r(4); d=(5*random.randint(-2,2),5*random.randint(-2,2)); q=(p[0]+d[0],p[1]+d[1]); u,v=r(7),r(7)
    w=(3*p[0]-u[0]-v[0]+5*random.randint(-2,2),3*p[1]-u[1]-v[1]+5*random.randint(-2,2)); A=[p,q,u,v,w]
    if len(set(A))==5 and spans(A):
        uv,uw,vw=sub(u,v),sub(u,w),sub(v,w)
        if same(J(uv),uv) and nu(uv)==nu(d): rec("10a",A)
        if same(J(uv),uw) and same(J(vw),vw) and nu(uv)==nu(uw)==nu(d): rec("10b",A)
    U=(5*random.randint(-2,2),5*random.randint(-2,2)); V=(5*random.randint(-2,2),5*random.randint(-2,2)); C,W=r(6),r(6)
    D=(U[0]+V[0]+W[0]-2*C[0],U[1]+V[1]+W[1]-2*C[1]); k=nu(U)
    for s in(2,3):
        f=lambda z:(z[0]+s*z[1])%5
        if len({(0,0),U,V,C,W})==5 and f(C) and f(W)==2*f(C)%5 and k<nu(V) and nu((W[0]-2*C[0],W[1]-2*C[1]))==k and det(V,D): rec("11",(U,V,C,W,s-5 if s==3 else s))
    if "9" not in found:
        u,v,b,e=U,V,C,W; dd=sub(e,b); A=[(0,0),u,v,b,e]
        a,c,m=det(v,dd),-det(u,dd),det(u,v); g=math.gcd(a,c,m)
        if g and len(set(A))==5 and infive(A,u) and infive(A,v):
            a,c,m=a//g,c//g,m//g
            if (a-c)%3==0 and m%2==0: rec("9",(u,v,b,dd,(a,c,m)))
    A=[r(5) for _ in range(5)]
    if "8" not in found and len(set(A))==5:
        ok=all(det(sub(q,p),sub(v,u)) and det(sub(q,p),(u[0]+v[0]-2*w[0],u[1]+v[1]-2*w[1])) for p,q,u,v,w in I.permutations(A))
        if ok:
            T=any(infive(A,sub(x,y)) and infive(A,sub(x,z)) for x,y,z in I.permutations(A,3))
            Cc=any(infive(A,sub(p,q)) and infive(A,(u[0]+v[0]+w[0]-3*p[0],u[1]+v[1]+w[1]-3*p[1])) for p,q,u,v,w in I.permutations(A))
            if not T and not Cc: rec("8",A)
for k in ("8","9","10a","10b","11"): print(k, found.get(k,"NONE FOUND"))
assert len(found)==5
