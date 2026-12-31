"""Run from this folder with python3 -B check.py. Uses only the standard library."""
import linear
from linear import i,j,x,y,z,w,t,one,exclude

C=(0,1,2)
S=(0,1)
def faces():
    a=lambda k:1+k%5
    b=lambda k:6+k%5
    for k in range(5):
        yield (0,a(k),a(k+1))
        yield (a(k+1),a(k),b(k))
        yield (b(k),a(k),b(k-1))
        yield (11,b(k+1),b(k))

F=list(faces())
P=F+sorted({tuple(sorted((u,v))) for f in F for u in f for v in f if u<v})
assert len(P)==50

def turn(a,b,k):
    for _ in range(k%6):a,b=-b,a+b
    return a,b

def compose(g,h):
    a,b,k=g
    c,e,l=h
    u,v=turn(c,e,k)
    return a+u,b+v,(k+l)%6

def inverse(g):
    a,b,k=g
    return (*turn(-a,-b,-k),(-k)%6)

def frame(f,p):
    # map from p to f (both face and edge frames start along first side)
    D=dict(zip(f,[(0,0),(1,0),(0,1)]))
    a,b=D[p[0]]
    c,e=D[p[1]]
    k=next(k for k in range(6) if turn(1,0,k)==(c-a,e-b))
    return a,b,k

def seams():
    for f in F:
        local=[p for p in P if set(p)<=set(f)]
        for p in local:
            for q in local:
                if p!=q:
                    yield p,q,compose(inverse(frame(f,p)),frame(f,q)),[one-i]
        for q in F:
            e=sorted(set(f)&set(q))
            if len(e)==2:
                yield f,q,compose(frame(f,e),inverse(frame(q,e))),[i]

def walks(s):
    # Consecutive steps use different faces. No four consecutive strips
    # may have a common icosahedral vertex.
    def visit(path,last,m,anchor):
        p=path[-1]
        yield p,m,len(path)-1,anchor
        if len(path)==8 or (len(path)>1 and len(p)==3):return
        for f in F:
            if f==last or not set(p)<=set(f):continue
            for q in P:
                if q==p or not set(q)<=set(f):continue
                tail=path[-3:]+[q]
                if (len(tail)==4 and all(len(e)==2 for e in tail)
                    and set.intersection(*map(set,tail))):continue
                g=compose(inverse(frame(f,p)),frame(f,q))
                normalized = anchor
                if last is None:
                    normalized = (f==C if s==S else q==S)
                yield from visit(path+[q],f,compose(m,g),normalized)
    yield from visit([s],None,(0,0,0),True)

M,anchored,targets={},{},{}
for s in (S,C):
    paths=list(walks(s))
    M[s],anchored[s],targets[s]={},{},[]
    for p in P:
        allpaths=sorted((d,m,a) for q,m,d,a in paths if p==q)
        assert allpaths and (p!=s or allpaths==[(0,(0,0,0),True)])
        M[s][p]=[m for d,m,a in allpaths]
        anchored[s][p]=[m for d,m,a in allpaths if a]
        if len(p)>=len(s) and any(a and d==allpaths[0][0] for d,m,a in allpaths):
            targets[s].append(p)
    if __name__=='__main__':print(s,'walks',len(paths),'anchored',sum(map(len,anchored[s].values())),
          'upper targets',len(targets[s]),flush=True)

def image(g,u):
    a,b,k=g
    X=a*j-b*i
    Y=b*j+(a+b)*i
    l,m,n=u
    for _ in range(k):l,m,n=-m-1,-n-1,-l-1
    return X+l,Y+m,n-X-Y

def tri(a,b,r):
    return a,b,-a-b-r

def inside(p,u):
    l,m,n=u
    if len(p)==3:return [-l,i-m,-j-n]
    return [-l,l-j+1,-m,m-i+1]

def forms(u,v,g):
    diff=[b-a for a,b in zip(u,image(g,v))]
    H=sum(diff)
    return [f for a in diff for f in (2*a-H,H-2*a)]

def far(u,v,ms,d):
    return [[d-f for f in forms(u,v,g)] for g in ms]

domain=[-i,i-j,one-j]
def zero():
    for s in M:
        for p,ms in anchored[s].items():
            if p==s:continue
            for r in (1,2):
                for h in (1,2):
                    u,v=tri(x,y,r),tri(z,w,h)
                    for g in ms:
                        exclude(domain+inside(s,u)+inside(p,v)+forms(u,v,g))

def glue():
    for s in M:
        for p,q,g,cond in seams():
            missing=set(compose(m,g) for m in anchored[s][p])-set(M[s][q])
            if not missing:continue
            for h in (1,2):
                v=tri(z,w,h)
                for k in range(3):
                    a=list(v)
                    a[k]+=2*h-3
                    b=image(inverse(g),a)
                    base=domain+cond+inside(p,v)+inside(q,b)
                    if linear.eliminate(base) is None:continue
                    for r in (1,2):
                        u=tri(x,y,r)
                        for m in sorted(missing):
                            d=t
                            exclude(base+inside(s,u)+[f-d for f in forms(u,b,m)],
                                    far(u,b,M[s][q],d+1))

L=6*i+4*j
H=2*i+6*j
def regions():
    # constraints, baseline, numerator for middle term or None
    yield [j-i],L-1,None
    yield [3*i-j],H-1,None
    common=[i-j+1,j-3*i+1]
    yield common+[j-2*i+2],L,8*i+18*j+1
    yield common+[j-2*i+1,2*i-j-1],L,8*i+18*j
    yield common+[j-2*i,2*i-j],L,16*i+14*j-2
    yield common+[2*i-j+1],H,16*i+14*j-1

exceptional={(S,(11,8,7)),(S,(7,8)),(S,(8,11)),(C,(11,9,8))}

def upper():
    for s in M:
        for p in targets[s]:
            ms=sorted(M[s][p])
            for r in (1,2):
                for h in (1,2):
                    u,v=tri(x,y,r),tri(z,w,h)
                    d=t
                    clauses=far(u,v,ms,d)
                    base=domain+inside(s,u)+inside(p,v)
                    if (s,p) not in exceptional:
                        exclude(base+[L-d,H-d],clauses)
                        continue
                    for cond,B,N in regions():
                        exclude(base+cond+[B+1-d]+([] if N is None else [N+1-3*d]),clauses)

def witness(cond,d,s,p,r,h,X,Y,Z,W):
    u,v=tri(X,Y,r),tri(Z,W,h)
    for a in inside(s,u)+inside(p,v):
        exclude(domain+cond+[one-a])
    for g in M[s][p]:
        exclude(domain+cond+[f+1-d for f in forms(u,v,g)])

def lower():
    O=0*one
    R=(11,9,8)
    U=(8,11)
    V=(7,8)
    witness([i],H-1,C,R,1,1,O,O,O,O)
    witness([j-i],L-1,S,U,1,2,O,O,j-1,i-1)
    witness([one-i,3*i-j],H-1,S,(3,8),2,2,j-1,i-1,j-1,i-1)
    witness([i-j+1,j-2*i],L,C,R,1,1,O,i,j-i-1,i)
    witness([2*i-j+1,j-3*i+1],H,S,U,1,2,j-i,j-2*i,i-1,O)
    for k,(cond,B,N) in enumerate(regions()):
        if N is None:continue
        # k = 2,3,4,5 correspond to j-2i <= -2, = -1, = 0, >= 1
        for e in (0,1):
            d=2*t+e
            extra=cond+[3*d-N,N-3*d-2,B+1-d]
            if e==0:
                y0=t-3*i-2*j+(2*i-j-1 if k==2 else O)
                witness(extra,d,S,V,2,2,t-2*i-2*j,y0,j-1,O)
            elif k>=4:
                z0=2*i+3*j-t-1
                witness(extra,d,S,U,1,1,j-i,i-1,z0,z0-(j-2*i if k==5 else one))
            else:
                witness(extra,d,S,V,1,2,j-1,one if k==2 else O,t-2*i-2*j+1,t-i-3*j-1)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    for part in (zero,glue,upper,lower):
        linear.calls=linear.splits=0
        part()
        print(part.__name__,'passed;',linear.calls,'calls,',linear.splits,'integer splits',flush=True)
