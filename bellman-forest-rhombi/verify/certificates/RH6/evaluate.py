"""Interval evaluation of the stationary formula. Run with assertions on.
All widths are deliberately rounded out with arb. Floats are used for work
ordering and proposals; no coverage test depends on their rounding.
"""
from form import *
from flint import ctx,arb_mat
from collections import Counter
import sys,time
ctx.prec=126
def precision(A):
    from decimal import Decimal
    d=Decimal(str(A))
    if not 0<d<5:raise ValueError('Expected a positive angle in degrees up to .085 radians')
    places=-d.adjusted()
    ctx.prec=126 if places<=4 else 96+28*places
def Q(v):return arb(str(v))
def box(l,h):return Q(l).union(Q(h))
def intersect(a,b):
    a,b=arb(a),arb(b)
    if not a.overlaps(b):raise No
    return a.intersection(b)
def cut(x,l,h):return intersect(x,box(l,h))
def show(x):return tuple((round(float(y.mid()),9),round(float(y.rad()),9)) for y in x)
def split(x):
    return (x.lower().union(x.mid()),x.mid().union(x.upper()))
def jetvars(x):
    return [Jet(a,[int(i==j) for j in range(len(x))]) for i,a in enumerate(x)]
def rad(x):return float(x.rad())
def mid(x):return float(x.mid())
def simple(x):return str(x.mid().str(19,radius=False))
class Stop(Exception):pass

def uc(p,M,Z):
    s=Geometry(p,M,Z)
    # Um and Uz/z, Umm for mean value theorem
    r=s.s;d=s.D
    j,k=s.J
    uk=8*r*p.h**2/d**2+8*(M-p.C)/p.S**3/((1+s.t[0]**2)*(1+s.t[1]**2))
    u=2*r*s.dm+2/p.S-j-k
    # 2 s dm = 8 s M/D^2
    u2=8*r/d**2+8*M*s.dm*(1/r-2*r/d**2)+sum(j**2*t for j,t in zip(s.J,s.t))
    return u,uk,u2
def coefs(p,c,A,B):
    j,k=c.J;M=c.dm;Z=c.dz
    r=-(A[0]+A[1])*c.D**2/c.s
    e=M/c.s;f=Z*p.h**2/c.s
    return (r*M-(B[0]+B[1])/p.S,r*Z*p.h**2-(B[0]-B[1])/p.S,
            j+e+p.h*Z,k+e-p.h*Z,j+f-p.h*M,-k+f+p.h*M)
FULLA=box(0,.052);WR=box(-.51,1.52)
def center(p,M,Z,w=(WR,WR),A=(FULLA,FULLA),B=(FULLA,FULLA),iters=32):
    old=rad(M)+rad(Z)
    for _ in range(iters):
        u,v,e,f,g,h=coefs(p,Geometry(p,M,Z),A,B)
        _,c,d=uc(p,M,Z)
        if d>0:
            M=intersect(M,M.mid()-(uc(p,M.mid(),Z)[0]+p.aa*(u+w[0]*e+w[1]*f))/d)
        if c>0:
            Z=intersect(Z,-p.aa*(v+w[0]*g+w[1]*h)/c)
        now=rad(M)+rad(Z)
        if now>=.93*old:break
        old=now
    ctr=Geometry(p,M,Z)
    u,v,e,f,g,h=coefs(p,ctr,A,B)
    U,V,_=uc(p,M,Z)
    u=-U/p.aa-u;v=-V*Z/p.aa-v
    det=e*h-f*g
    if not det.contains(0):
        w=[intersect(w[0],(h*u-f*v)/det),intersect(w[1],(e*v-g*u)/det)]
    return ctr,w

def ids(span,balanced=True):
    # All admissible counts. The floor is determined with exact Arb comparisons.
    n=2
    if span>10:n=max(2,int(span.lower().floor().unique_fmpz())//2-1)
    while n>2 and not span>2*(n-1)+1:n-=1
    while not span<2*n-2:
        if not span>2*n+1 and not span<2*n-1 and (n<4 or not span>2*n+Q(".60")):yield n,-1
        if not span>2*n-1:
            indices=[0] if n==2 else positions(1,n-2) if balanced else range(1,n-1)
            if n>=5 and span>2*n-2+Q('.52'):indices=sorted({1,n-2,(n-1)//2})
            for i in indices:yield n,i
        n+=1
def price(b):
    if b.short>=0:return box(0,.1 if b.free else 1.52)
    if b.fixed():return WR
    c=b.mode[b.dep]
    if c=='A':return arb(0)
    if c=='K':return box(-.0965 if b.count()>=4 else -.51,0)
    return box(-.0965 if b.count()>=4 else -.51,.26)
def bounds(b,S,w):
    w=intersect(price(b),w)
    if b.fixed():
        zero(S-(2*b.count()-1))
        return [w]
    R=S-(2*b.count()-1)
    z=[]
    if b.short>=0:
        between(R,-1,0)
        if b.free:
            ge(Q('.52'),R+1)
            for j in [b.short-1,b.short]:
                if j not in (0,len(b.mode)-1) and b.mode[j]!='A':raise No
    else:
        between(R,0,2)
    for f in b.free:
        hi=Q('1.13' if b.short>=0 else '1.33' if b.count()>=4 else '1.61')
        z.append(intersect(arb(1).union(hi),arb(1).union(1+R+int(b.short>=0))))
    return z

def slopes(p,c,i,b,x):
    ans=solve(p,c.s,c.t[i],c.span[i],b,x,True)
    for t in ans.eq:zero(t)
    return ans
def testside(p,c,i,b,x,w):
    try:
        a=slopes(p,c,i,b,x)
        return intersect(w,a.price),intersect(FULLA,a.start),intersect(FULLA,a.end)
    except Wide:return w,FULLA,FULLA

def refine_side(p,c,i,b,x,w):
    # contract using the equalities at the free spacings
    S=c.span[i];R=S-(2*b.count()-1)
    w=intersect(w,price(b))
    for _ in range(8):
        if b.fixed():x=[intersect(x[0],w)]
        if b.short>=0:
            y=R+1-sum(z-1 for z in x)
            between(y,0,1)
            # common marginal at short gap at least 2 k(l/2)
            if y>0:ge(w,2*p.k(y/2))
            if b.short not in (0,len(b.reps)-1):
                for j in [b.short-1,b.short]:
                    if b.mode[j]!='A':
                        if j not in (0,len(b.mode)-1):ge(y,arb('.396'))
                        else:
                            slope=c.s if j==0 else c.t[i]
                            ge(y,arb('.46')/(slope/p.a+arb('.16')))
        try:a=slopes(p,c,i,b,x)
        except Wide:return x,(w,FULLA,FULLA)
        w=intersect(w,a.price)
        info=w,intersect(a.start,FULLA),intersect(a.end,FULLA)
        if not b.free:return x,info
        z=[]
        for h,j in enumerate(b.free):
            k=(p.k(a.u[j])+p.k(a.d[j+1])-2*w)/(1-p.aa*w)
            k=intersect(k,box('.498',1.31))
            xh=intersect(x[h],2*(p.a*(k/2).sqrt()).asin()/p.a)
            if b.dep>=0 and b.mode[b.dep]=='M':
                y=b.dep
                kk=(p.k(a.u[y])+p.k(a.d[y+1])-2*w)/(1-p.aa*w)
                kk=intersect(kk,box('.498',1.31))
                xh=intersect(xh,2+R-2*(p.a*(kk/2).sqrt()).asin()/p.a)
            z.append(xh)
        if sum(map(rad,z))>.85*sum(map(rad,x)):return z,info
        x=z
    return x,info

def improve(p,bs,xx):
    m,z=xx[:2];k=2+bs[0].dim()
    x=[xx[2:k],xx[k:]]
    w=[X[0] if b.fixed() else price(b) for b,X in zip(bs,x)]
    # stationary center contraction alternating with the two lists
    for i in range(5):
        geom=Geometry(p,m,z)
        ss=[]
        for j,b in enumerate(bs):
            x[j],env=refine_side(p,geom,j,b,x[j],w[j])
            ss.append(env)
        w,A,B=zip(*ss)
        c,wn=center(p,m,z,w,A,B,2)
        w=wn
        skip=rad(c.m)+rad(c.z)>.8*(rad(m)+rad(z))
        m,z=c.m,c.z
        for j,b in enumerate(bs):
            if b.fixed():x[j][0]=w[j]
        if skip:break
    return [m,z]+x[0]+x[1]

def matrix(column):return arb_mat([[a] for a in column])
def newton(p,bs,xx,iterations=8):
    """Return (enclosure,unique) with contraction/inclusion test."""
    for s in range(iterations):
        try:
            F=system(p,bs,jetvars(xx),True)[0]
            for y in F:zero(y.x)
            J=arb_mat([y.v for y in F])
            midx=[z.mid() for z in xx]
            f=matrix(system(p,bs,midx,False)[0])
            if any(not a.is_finite() for a in J) or any(not a.is_finite() for a in f):break
            # Precondition and use a Krawczyk test. All operations are enclosures.
            D=J.mid().inv().mid()
            n=len(xx)
            T=arb_mat([[int(i==j) for j in range(n)] for i in range(n)])-D*J
            X=matrix(midx)
            Y=(X-D*f+T*(matrix(xx)-X)).entries()
            q=arb(0)
            for row in T.tolist():q=q.max(sum(abs(a) for a in row))
            yes=q<1 and all(a.contains_interior(b) for a,b in zip(xx,Y))
            new=[intersect(a,b) for a,b in zip(xx,Y)]
            if yes:return new,True
            if sum(map(rad,new))>.85*sum(map(rad,xx)):return new,False
            xx=new
        except (Wide,ZeroDivisionError,ValueError):break
    return xx,False

def valid(p,bs,xx):
    """Strict checks for existence of the indicated path at a simple root."""
    e,c,dirs=system(p,bs,xx,True)
    for i,(b,a) in enumerate(zip(bs,dirs)):
        for j,ch in enumerate(b.mode):
            if ch=='M':assert a.u[j]+a.d[j+1]>a.gaps[j]
            if ch=='A':assert a.u[j]+a.d[j+1]<a.gaps[j]
            if ch=='K':assert a.flows[j]>0 and a.flows[j]<p.H(a.u[j],a.d[j+1],a.gaps[j])
            if j in b.free or j==b.dep:assert a.gaps[j]>1
        for j,m in enumerate(b.reps):
            if m>1:
                left=a.d[j];right=a.u[j]
                assert j>0
                rule=b.mode[j-1]
                if rule=='M':
                    x=p.k(left)+p.T(a.gaps[j-1])*p.j(left)
                else:x=2*p.k(left)+a.flows[j-1]
                mu=x-2*p.k(right)
                last=mu+2*(m-2)*(p.k(left)-p.k(right))
                cap=p.H(right,left,1)
                for z in [mu,last]:
                    assert z>0 and (z<cap or (b.fixed() and b.mode=='MM' and b.short<0))
        assert all(t>0 for t in a.d+a.u)
        if b.short>=0:assert a.lengths[b.short]<1
        assert c.span[i]>2
    assert c.s>0 and c.t[0]>0 and c.t[1]>0
    assert c.r-abs(c.beta)>p.a and all(y+2*p.a<p.b for y in c.y)
    assert c.m>Q('.5135') and c.m<Q('.537')
    for X in [c.m+c.z,c.m-c.z]:assert X>Q('.479') and X<Q('.566')
    assert all(num(v).contains(0) for v in e)
    return value(p,c,bs,dirs)

def signature(b):
    # Reverse the central subchain between fixed unit M bridges.
    # Those two charges separate in their incident cut distances.
    if ((b.mode,b.short,b.free,b.dep) in
        [('MMKAKMM',-1,(0,6),3), ('MMAAMM',3,(0,5),-1)] and
        all(t==1 for i,t in enumerate(b.reps) if i not in (2,len(b.reps)-3))):
        return ('inner',b.mode,tuple(sorted((b.reps[2],b.reps[-3]))))
    if not b.free and b.dep<0 and b.short>=0:
        if b.mode=='MAM' and b.reps==(1,1,1,1) and b.short in (1,2):
            return 'twin'
        if b.mode=='MAAM' and b.short==2:
            return ('middle',tuple(sorted([b.reps[1],b.reps[3]])))
    return b
def same(p,bs,xx,o):
    if tuple(map(signature,bs))!=tuple(map(signature,o[1])):return False
    for r in [arb('1e-17'),p.a**2/1000,p.a**3/1000]:
        halo=[arb(z.mid(),r) for z in xx]
        if all(q.contains_interior(u) and q.contains_interior(v) for q,u,v in zip(halo,xx,o[2])):
            if newton(p,bs,halo,1)[1]:return True
    return False
class Evaluation:
    def __init__(self,p,verbose=0,balanced=True):
        self.balanced=balanced
        self.p=p;self.cnt=Counter();self.roots=[];self.verbose=verbose
    def candidates(self,M,Z):
        p=self.p
        c,w=center(p,M,Z)
        sides=[]
        for i in range(2):
            possible=[]
            for n,h in ids(c.span[i],self.balanced):
                for b in branches(n,h,self.balanced):
                    try:
                        ww=intersect(w[i],price(b))
                        x=bounds(b,c.span[i],ww)
                        x,info=refine_side(p,c,i,b,x,ww)
                        possible.append((b,x,info))
                    except No:pass
            sides.append(possible)
        for it in range(6):
            inf=[]
            for part in sides:
                if not part:raise No
                vals=[v[2] for v in part]
                env=list(vals[0])
                for entry in vals[1:]:
                    for j,y in enumerate(entry):env[j]=env[j].union(y)
                inf.append(env)
            nc,nw=center(p,c.m,c.z,*zip(*inf))
            old=sum(len(part) for part in sides)
            parts=[]
            for i,part in enumerate(sides):
                possible=[]
                for b,x,info in part:
                    try:
                        ww=intersect(nw[i],info[0])
                        x,t=refine_side(p,nc,i,b,x,ww)
                        possible.append((b,x,t))
                    except No:pass
                parts.append(possible)
            sides=parts
            done=(sum(len(part) for part in sides)==old and rad(nc.m)+rad(nc.z)>.9*(rad(c.m)+rad(c.z)))
            c=nc
            if done:break
        return c,sides
    def process(self,bs,xx,depth=0):
        p=self.p;self.cnt['boxes']+=1
        try:
            xx=improve(p,bs,xx)
            yy,unique=newton(p,bs,xx)
            if not unique and max(map(rad,yy))<1e-20:
                halo=[arb(z.mid(),arb('1e-17')) for z in yy]
                assert all(q.contains_interior(u) for q,u in zip(halo,yy))
                yy,unique=newton(p,bs,halo)
            if unique:
                for i in range(8):
                    yy,_=newton(p,bs,yy)
                    if max(map(rad,yy))<2.0**(-.73*ctx.prec):break
                test=system(p,bs,yy,True)
                cost=value(p,test[1],bs,test[2])
                if self.verbose>1:print('root',bs,show(yy),cost)
                self.roots.append((cost,bs,yy));return
            xx=yy
        except No:return
        widths=[rad(x) for x in xx]
        # variables have different natural scales
        widths[0]*=8/float(p.aa.mid());widths[1]*=2/float(p.aa.mid())
        k=max(range(len(xx)),key=widths.__getitem__)
        if depth>=160 or widths[k]<1e-22:
            print('stuck',depth,bs,xx);raise Stop
        for sub in split(xx[k]):
            self.process(bs,xx[:k]+[sub]+xx[k+1:],depth+1)
    def isolate(self):
        p=self.p
        M=box(.5135,.537);Z=box(-.0435,.0435)
        c,sides=self.candidates(M,Z)
        if self.verbose>0:print('init',show([c.m,c.z]+c.span),[len(x) for x in sides],flush=True)
        for s,t in product(*sides):
            b,x,inf=s;d,y,j=t
            if b>d:continue # exchange symmetry
            self.cnt['pairs']+=1
            try:
                H,_=center(p,c.m,c.z,*zip(inf,j))
            except No:continue
            self.process([b,d],[H.m,H.z]+x+y)
        self.roots.sort(key=lambda s:s[0].mid())
        assert self.roots
    def run(self):
        p=self.p;self.isolate()
        cost,bs,xx=self.roots[0]
        V=valid(p,bs,xx)
        assert all(V<o[0] or same(p,bs,xx,o) for o in self.roots[1:])
        if self.verbose>=0:print('best',V,[b.label() for b in bs],show(xx),'roots',len(self.roots),self.cnt,flush=True)
        return self.roots[0]
if __name__=='__main__':
    for A in sys.argv[1:]:
        start=time.time()
        print('angle',A,flush=True)
        precision(A)
        p=Param(Q(A)*arb.pi()/180)
        assert 0<p.a<Q('.085')
        v,_,_=Evaluation(p,1).run()
        print('unit-side E',v*p.a.sin())
        print('seconds',time.time()-start)
