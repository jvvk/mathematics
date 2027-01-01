"""Reconstruct the optimal normalized chain and check Euclidean link lengths.
python3 -B witness.py 4.7       prints CSV, in width units
python3 -B witness.py 3.5 real  prints CSV, in unit-side rhombus units
A circular step uses the indicated center and positive angular sweep (radians).
"""
from evaluate import *
import json
def add(A,B):return (A[0]+B[0],A[1]+B[1])
def sub(A,B):return (A[0]-B[0],A[1]-B[1])
def scale(A,t):return (t*A[0],t*A[1])
def vec(q):return (cos(q),sin(q))
def dot(A,B):return A[0]*B[0]+A[1]*B[1]
def I(x,y):return scale(vec((x+y)/2),1/cos((x-y)/2))
def close(x):
    assert x.contains(0) and abs(x)<arb('1e-15'), x

def expanded(p,s,t,ans,b):
    """yield (length,d,u,bridge,mark,lambda) one per gap"""
    for i,m in enumerate(b.reps):
        d,u=ans.d[i],ans.u[i]
        if m>1:
            L=b.mode[i-1]
            marginal=p.k(d)+p.T(ans.gaps[i-1])*p.j(d) if L=='M' else 2*p.k(d)+ans.flows[i-1]
            cap=p.H(u,d,1)
            for r in range(m-1):
                mu=marginal-2*p.k(u)
                lam=mu/cap
                if b.fixed() and b.mode=='MM':
                    close(lam-1)
                    lam=arb(1)
                else:assert lam>0 and lam<1
                yield (1,d,u,1,'M' if lam==1 else 'K',lam)
                marginal=mu+2*p.k(d)
        if i==len(b.mode):
            yield (ans.lengths[i],d,u,0,'end',0)
        else:
            M=b.mode[i];g=ans.gaps[i]
            lam=ans.flows[i]/p.H(u,ans.d[i+1],g) if M=='K' else int(M=='M')
            yield (ans.lengths[i],d,u,g,M,lam)

def half(p,c,ans,b,i):
    a=p.a; sign=1-2*i
    t=c.t[i]
    start=(2*c.m,-2*c.z*p.h*sign)
    top=(c.m+sign*c.z,p.S-p.C*t)
    q=c.r+sign*c.beta
    close(dot(start,vec(q))-1)
    close(dot(top,vec(p.b))-1)
    steps=[(start,None)]
    rows=list(expanded(p,c.s,t,ans,b))
    for j,(length,d,u,g,ch,lam) in enumerate(rows):
        x=q+a*d
        q=q+a*length
        tail=steps[-1][0]
        if ch=='end':
            more=[(top,None)]
        else:
            y=q+a*g
            J=I(q,y)
            if ch=='M':
                more=[(J,None)]
            else:
                r=q+a*u
                z=y-a*rows[j+1][1]
                U=I(q,r);V=I(z,y)
                if ch=='A':
                    assert z>r
                    more=[(U,None),(vec(r),None),(vec(z),z-r),(V,None)]
                else:
                    close(z-r)
                    more=[(add(scale(J,lam),scale(P,1-lam)),None) for P in (U,V)]
            close(dot(more[-1][0],vec(y))-1)
        head=more[0][0]
        close(dot(head,vec(q))-1)
        close(dot(sub(tail,head),vec(x)))
        assert dot(sub(head,tail),(-sin(x),cos(x)))>0
        steps.extend(more)
        q+=a*g
    close(q-c.y[i])
    return steps
def path(p,bs,xx):
    _,c,a=system(p,bs,xx,True)
    X,Y=[half(p,c,t,b,i) for i,(t,b) in enumerate(zip(a,bs))]
    base=X[0][0]
    def tr(pt):return sub(base,(pt[0],-pt[1]))
    for z in sub(X[-1][0],tr(Y[-1][0])):close(z)
    chain=[(P,None if h is None else ((arb(0),arb(0)),h)) for P,h in X]
    for j in reversed(range(1,len(Y))):
        arc=Y[j][1]
        chain.append((tr(Y[j-1][0]),None if arc is None else (base,arc)))
    for q in chain[-1][0]:close(q)
    lengths=[]
    for (P,_),(T,arc) in zip(chain,chain[1:]):
        d=sub(T,P)
        lengths.append(arc[1] if arc else sqrt(dot(d,d)))
    close(sum(lengths)-value(p,c,bs,a))
    return chain
def csv(p,chain,real):
    scale=p.a.sin() if real else arb(1)
    print('step,x,y,center_x,center_y,sweep_radians')
    for i,(pt,arc) in enumerate(chain):
        row=['start' if i==0 else 'arc' if arc else 'line']+[simple(scale*r) for r in pt]
        row+=['','',''] if arc is None else [simple(scale*r) for r in arc[0]]+[simple(arc[1])]
        print(','.join(row))
def calc(A):
    precision(A)
    p=Param(Q(A)*arb.pi()/180)
    assert p.a>0 and p.a<Q('.085')
    ev=Evaluation(p,-1)
    v,bs,xx=ev.run()
    return p,v,bs,xx,ev
if __name__=='__main__':
    p,v,bs,xx,ev=calc(sys.argv[1])
    csv(p,path(p,bs,xx),sys.argv[2:]==['real'])
