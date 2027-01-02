# Written by Claude Fable as an independent check (no code shared with verify/certificate).
# The check() calls, the pass/fail exit and the label updates were added by Claude (Opus 5.5)
# after the Codex referee review of 2 January 2027; the tests themselves are Fable's.
# Labels refer to the built paper: Theorem 4, Lemma 4.5, equations (3) and (4).
# Run as: python3 checks.py   (exit status 0 means every check passed)
import itertools, math, random, sys
from fractions import Fraction as F
import sympy as sp, numpy as np
random.seed(1); rng=np.random.default_rng(1)
FAILED=[]
def check(cond, msg):
    print("  [PASS]" if cond else "  [FAIL]", msg)
    if not cond: FAILED.append(msg)

print("T1 gradient sandwich (Lemma 3.1), symbolic, n=3")
q=sp.Matrix(sp.symbols('q1:4')); d=sp.Matrix(sp.symbols('d1:4')); w=sp.Matrix(sp.symbols('w1:4')); wp=sp.Matrix(sp.symbols('v1:4'))
r2=(q-w).dot(q-w); qp=q+d
up=(qp-w).dot(qp-w)-r2-(2*(q-w).dot(d)+d.dot(d))
rp2=(qp-wp).dot(qp-wp)   # r(z')^2
lo=(rp2-(q-wp).dot(q-wp))-(2*(q-wp).dot(d)+d.dot(d))  # r'^2-|q-w'|^2 equals claimed lower expr
print("  upper identity residual:",sp.expand(up)," lower identity residual:",sp.expand(lo))
check(sp.expand(up)==0 and sp.expand(lo)==0, "T1 both residuals are zero")

print("T2 ball <-> half-space identity (Prop 3.3), symbolic")
y=sp.Matrix(sp.symbols('y1:4')); N=sp.Matrix(sp.symbols('n1:4')); R=sp.symbols('R')
lhs=(y-w-R*N).dot(y-w-R*N)-R**2
rhs=(y-w).dot(y-w)-2*R*N.dot(y-w)+R**2*(N.dot(N)-1)
print("  residual:",sp.expand(lhs-rhs),"(so with |N|=1: in ball iff |y-w|^2<2R N.(y-w))")
T=F(0); r=F(1); seq=[]
for k in range(12):
    seq.append(T); T=T+(r+T)/2
print("  T_k:",[float(t) for t in seq[:8]],"closed form (3/2)^k-1:",all(seq[k]==F(3,2)**k-1 for k in range(12)))
check(sp.expand(lhs-rhs)==0 and all(seq[k]==F(3,2)**k-1 for k in range(12)), "T2 residual zero and T_k=(3/2)^k-1")

print("T3 part (3) of Theorem 4")
for k in range(1,7):
    lam=sp.symbols('l0:%d'%(k+1)); S=sum(lam)
    e=sum(l**2 for l in lam)+sum(lam[i]*lam[j]*sp.Rational(-1,k) for i in range(k+1) for j in range(k+1) if i!=j)
    t=(1+sp.Rational(1,k))*sum(l**2 for l in lam)-sp.Rational(1,k)*S**2
    check(sp.expand(e-t)==0, "T3 Jung identity for k=%d"%k)
print("  identity sum l^2 - (1/k) sum_{i!=j} l_i l_j = (1+1/k) sum l^2 - (1/k)(sum l)^2: OK k=1..6")
worst={}; used=0
for n in range(1,7):
    for k in range(1,n+1):
        m=-9
        for _ in range(4000):
            U=rng.normal(size=(k,n)); U/=np.linalg.norm(U,axis=1)[:,None]
            lam=rng.random(k)+1e-3
            u0=-(lam@U); nn=np.linalg.norm(u0)
            if nn<1e-9: continue
            A=np.vstack([u0/nn,U])
            if np.linalg.matrix_rank(A[1:]-A[0])<k: continue
            used+=1
            G=A@A.T; mn=min(G[i,j] for i in range(k+1) for j in range(i))
            m=max(m,mn+1/k)
        worst[(n,k)]=m
print("  max over random balanced configs of (min_ij G_ij + 1/k) [claim: <=0]:",round(max(worst.values()),6))
check(used>10000 and all(v>-9 for v in worst.values()) and max(worst.values())<=1e-9, "T3 no balanced configuration beats -1/k (%d configurations)"%used)
simplex_ok=True
# regular simplex sharpness
for k in range(1,6):
    E=np.eye(k+1)-1/(k+1); E/=np.linalg.norm(E,axis=1)[:,None]; G=E@E.T
    print("  regular simplex k=%d offdiag=%.6f  -1/k=%.6f"%(k,G[0,1],-1/k))
    simplex_ok&=abs(G[0,1]+1/k)<1e-12
check(simplex_ok, "T3 regular simplex attains -1/k")
found=0
# Step 4 reduction: minimal positive combination gives affinely independent
bad=0
for _ in range(300):
    n=3; U=rng.normal(size=(7,n)); U/=np.linalg.norm(U,axis=1)[:,None]
    from scipy.optimize import linprog
    best=None
    for size in range(2,6):
        for S in itertools.combinations(range(7),size):
            A=np.vstack([U[list(S)].T,np.ones(size)]); b=np.r_[np.zeros(n),1]
            res=linprog(-np.r_[np.zeros(size),1],A_eq=np.c_[A,np.zeros(n+1)],b_eq=b,
                        A_ub=np.c_[-np.eye(size),np.ones(size)],b_ub=np.zeros(size),bounds=[(None,None)]*(size+1))
            if res.status==0 and -res.fun>1e-7: best=S;break
        if best: break
    if best:
        found+=1
        P=U[list(best)]
        if np.linalg.matrix_rank(P[1:]-P[0],tol=1e-9)<len(best)-1: bad+=1
        if len(best)-1>n: bad+=1
print("  minimal strictly-positive zero combinations not affinely independent or k>n:",bad,"of",found)
check(found>0 and bad==0, "T3 minimal positive combinations are affinely independent with k<=n")

print("T4 Example 7.3 (seven half-planes)")
big=F(10**6)
H=[('x','>',0),('y','>',0),('x','<',0),('y','<',0),('x','>',1),('y','>',1),('x','<',1)]
def nonempty(idx):
    lo={'x':-big,'y':-big}; hi={'x':big,'y':big}
    for i in idx:
        c,s,v=H[i]
        if s=='>': lo[c]=max(lo[c],F(v))
        else: hi[c]=min(hi[c],F(v))
    return all(lo[c]<hi[c] for c in 'xy')
far=[(i+1,j+1) for i in range(7) for j in range(i+2,7) if nonempty([i,j])]
two=[(i+1,i+3) for i in range(5) if nonempty([i,i+2])]
tri=[(i+1,i+2,i+3) for i in range(5) if nonempty([i,i+1,i+2])]
cons=[(i+1,i+2) for i in range(6) if not nonempty([i,i+1])]
print("  pairs >=2 steps apart with INTERSECTING domains:",far)
print("  pairs exactly 2 steps apart intersecting:",two," consecutive triples intersecting:",tri," consecutive pairs disjoint:",cons)
pt=(F(1,2),F(0)); in1=pt[0]>0; in7=pt[0]<1
print("  (1/2,0) in copy1:",in1," in copy7:",in7)
check(in1 and in7, "T4 the point (1/2,0) lies in copies 1 and 7")
print("  labels (angles of inward normals)/pi:",[0,.5,1,1.5,2,2.5,3])
check(far==[(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)] and two==[] and tri==[] and cons==[], "T4 Example 7.3: copies two apart disjoint, no triple of consecutive copies meets, consecutive copies meet")

print("T5 equivariance (4) and lift f")
mx=0;mono=True;shift=0
for _ in range(2000):
    A=rng.normal(size=(2,2))
    if np.linalg.det(A)<0: A[:,0]*=-1
    b=rng.normal(size=2); th=rng.uniform(-6,6); c=rng.normal()
    u=np.array([math.cos(th),math.sin(th)]); Au=np.linalg.inv(A).T@u; lam=1/np.linalg.norm(Au); uf=Au*lam
    z=rng.normal(size=2)*3; Tz=A@z+b
    mx=max(mx,abs((uf@Tz-(lam*c+uf@b))-lam*(u@z-c)))
    # lift monotone and f(t+pi)=f(t)+pi
    ts=np.linspace(0,4*math.pi,4001); V=(np.linalg.inv(A).T@np.vstack([np.cos(ts),np.sin(ts)])); f=np.unwrap(np.arctan2(V[1],V[0]))
    mono&=bool(np.all(np.diff(f)>0)); shift=max(shift,abs((f[1000]-f[0])-math.pi))
print("  max |(u_f.Tz - (lam c + u_f.b)) - lam (u.z - c)| =",mx," f increasing:",mono," max|f(t+pi)-f(t)-pi|=",shift)
check(mx<1e-9 and mono and shift<1e-9, "T5 transformation rule exact to 1e-9, lift increasing with f(t+pi)=f(t)+pi")

print("T6 examples: nearest failure sets")
def Cquad(x1,x2,M=200000):
    ts=np.linspace(0,2*math.pi,M,endpoint=False); v=np.vstack([x1*np.cos(ts),x2*np.sin(ts)])  # g-unit vectors
    # failure time along v: first t with x+tv leaving quadrant
    with np.errstate(divide='ignore'):
        t1=np.where(v[0]<0,-x1/v[0],np.inf); t2=np.where(v[1]<0,-x2/v[1],np.inf)
    t=np.minimum(t1,t2); r=t.min(); idx=np.where(t<r+1e-9)[0]
    return r,[(round(v[0,i],6),round(v[1,i],6)) for i in idx]
rq,Cq=Cquad(3,.7)
print("  quadrant x=(3,0.7): r_x =",rq,"; sampled directions within 1e-9 of the minimum:",Cq)
# The sampling tolerance admits near-minimisers next to each true minimum, so the sample can list more
# than two directions. The two true nearest failure directions are -x_1 e_1 and -x_2 e_2; each listed
# direction must lie within 1e-3 of one of them, and both must be hit.
true=[np.array([-3.,0.]),np.array([0.,-.7])]
near=[min(range(2),key=lambda i:np.linalg.norm(np.array(c)-true[i])) for c in Cq]
check(abs(rq-1)<1e-9 and all(np.linalg.norm(np.array(c)-true[i])<1e-3 for c,i in zip(Cq,near)) and set(near)=={0,1},
      "T6 quadrant: r_x=1 and every sampled minimiser lies next to -x_1 e_1 or -x_2 e_2, both hit")
x=np.array([1.3,-.4,2.]); ts=rng.normal(size=(200000,3)); ts/=np.linalg.norm(ts,axis=1)[:,None]; v=ts*np.linalg.norm(x)
# failure iff v=-s x, s>0; time 1/s. g-unit v has |v|=|x| so only v=-x fails, at time 1
hopf=float(np.min(np.linalg.norm(np.cross(x,v),axis=1)/np.linalg.norm(v,axis=1)))>0
print("  Hopf: only g-unit direction hitting 0 is -x, time |x|/|x| = 1 (analytic); sample min dist of g-unit rays to origin > 0 for v != -x:",hopf)
check(hopf, "T6 Hopf: no sampled direction other than -x meets the origin")

print("T7 Lemma 4.5 on support functions of random polygons (restricted to a label interval)")
bad=0;tot=0
for _ in range(300):
    P=rng.normal(size=(6,2)); a,bnd=sorted(rng.uniform(-4,4,size=2))
    if bnd-a<0.5: continue
    h=lambda t: max(math.cos(t)*P[:,0]+math.sin(t)*P[:,1])
    th=rng.uniform(a+.1,bnd-.1)
    g=lambda s: math.sqrt(1+s*s)*h(th+math.atan(s))
    e=1e-6; dl=(g(0)-g(-e))/e; dr=(g(e)-g(0))/e
    if dl>dr+1e-4: bad+=1
    dd=(dl+dr)/2
    p=h(th)*np.array([math.cos(th),math.sin(th)])+dd*np.array([-math.sin(th),math.cos(th)])
    for ph in np.linspace(max(a,th-math.pi+1e-3),min(bnd,th+math.pi-1e-3),400):
        tot+=1
        if math.cos(ph)*p[0]+math.sin(ph)*p[1]>h(ph)+1e-4: bad+=1
print("  violations of u_phi.p<=h(phi), |phi-theta|<pi:",bad,"of",tot)
check(tot>0 and bad==0, "T7 no violations in %d inequality checks"%tot)
print("T8 model check of Lemmas 3.1-3.2: Omega = R^2 minus the closed square K=[-1,1]^2, r=dist(.,K)")
def distsq(p):  # K=[-1,1]^2
    c=np.clip(p,-1,1); return np.linalg.norm(p-c),c
mxg=0;mxr=0;pts=0
for _ in range(2000):
    p=rng.uniform(-5,5,size=2)
    if abs(p[0])<=1 and abs(p[1])<=1: continue
    pts+=1
    r,w=distsq(p); Nn=(p-w)/r; t=rng.uniform(0,r)
    r1,w1=distsq(p+t*Nn); mxr=max(mxr,abs(r1-r-t)+np.linalg.norm(w1-w))
    e=1e-6; gr=np.array([(distsq(p+e*np.eye(2)[i])[0]-distsq(p-e*np.eye(2)[i])[0])/(2*e) for i in range(2)])
    mxg=max(mxg,np.linalg.norm(gr-Nn))
print("  max |grad r - N| =",mxg,"  max |r(q+tN)-(r+t)|+|w(q+tN)-w| =",mxr)
check(pts>1000 and mxg<1e-6 and mxr<1e-9, "T8 unit gradient and growth along N hold at %d points"%pts)
# Open quadrant {x>0,y>0}, q=(1,1): distance to the complement is 1, attained at (0,1) and (1,0),
# and the open chord between them lies in the quadrant.
qq=np.array([1.,1.]); ts=np.linspace(0,1,2001)[1:-1]
chord_in=all(t>0 and 1-t>0 for t in ts)
check(min(qq)==1 and np.linalg.norm(qq-np.array([0.,1.]))==1 and np.linalg.norm(qq-np.array([1.,0.]))==1 and chord_in,
      "T8 quadrant: q=(1,1) has nearest failure points (0,1) and (1,0), and the open chord between them lies in the quadrant")
print()
if FAILED:
    print("FAILED:", len(FAILED), "check(s)"); sys.exit(1)
print("ALL CHECKS PASSED")
