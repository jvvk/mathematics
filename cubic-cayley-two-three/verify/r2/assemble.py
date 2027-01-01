"""Examples in the proof coordinates. Check each final edge against the group labels."""
from verify import *
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')


def build(C,R,w,m,s):
    n=len(C)
    G=circles(w,n*m)
    def use(mode,k,h,param,left=0,shift=0):
        key=(mode,k,h,param)
        def place(x):
            i,t=divmod(x,n*h)
            q,j=divmod(i+left,w)
            return j*n*m+(t+n*(shift+q*s))%(n*m)
        apply(G,edits(C,key,R[key]),place)
    if w==1:pass
    elif (w<=3 and m<14) or m<7:use('full',w,m,s)
    elif w<=3:
        if min(s,m-s)>=8:use('fold',2*w,8,w)
        else:use('roll',w,14,s if s<8 else s-m)
    elif w<=13:use('tile',w,7,0)
    else:
        i=0
        band=0
        while i<w-1:
            step=3 if w-1-i>=6 else w-1-i
            assert step in (3,4,5)
            use('tile',step+1,7,0,i,band)
            i+=step
            band=7-band
    check(G)
    return G

def direct(L,T,P,G,w,m,s):
    n=len(P)
    # Derive colour sequence and prefix increments afresh
    def colour(u,v):
        if u%2:u,v=v,u
        return T.index(mul(inverse(L[u//2]),L[v//2]))
    # expressed in (d,z) throughout
    if n==120:inc=[(0,0),(-1,1),(-1,0)] # d=-e2, z=e1-e2
    else:inc=[(0,0),(0,-1),(1,0)]
    def rep(i,t):
        q,r=divmod(i,w)
        return r,(t+q*s)%m
    H=[(0,0)]
    for u,v in zip(P,P[1:]+P[:1]):
        x,y=inc[colour(u,v)]
        a,b=H[-1]
        H.append((a-x,b-y) if u%2 else (a+x,b+y))
    assert H[-1]==(0,1)
    def decode(x):
        l,v=divmod(x,n)
        i,t=divmod(l,m)
        return P[v],rep(i+H[v][0],t+H[v][1])
    for x,neighbors in enumerate(G):
        u,(i,t)=decode(x)
        if u%2:continue
        for y in neighbors:
            v,r=decode(y)
            assert v%2
            r1,r2=inc[colour(u,v)]
            assert r==rep(i+r1,t+r2)

if __name__=='__main__':
    assert __debug__
    data=json.loads(Path(__file__).with_name('witness.json').read_text())
    for (L,T),(P,rows) in zip(group_checks(),data):
        C=polygon(L,T,P)
        R={tuple(r[:4]):r[4] for r in rows}
        for w,m,s in [(1,1,0),(2,3,1),(3,13,7),(4,4,2),(5,8,7),(13,13,5),
                      (14,14,0),(15,15,0),(16,16,0),
                      (2,14,7),(3,15,8),(2,16,8),(3,17,9),(3,31,24),
                      (2,77,56),(23,41,12),(36,36,0)]:
            G=build(C,R,w,m,s)
            direct(L,T,P,G,w,m,s)
            print(w,m,s,len(G))
