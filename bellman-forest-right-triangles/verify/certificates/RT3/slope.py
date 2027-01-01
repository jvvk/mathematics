from check import *
from orders import getrows
from explore import lp
from itertools import product
from scipy.optimize import root as solve
def sys(k,v,old,info=False):
    l,A,n,d,y,m=v
    r=1/k;R=k+r;c=1/rt(1+k*k);s=k*c
    L=rt(1-l*l);a=rt(1-A*A)
    B,b=ang(1,-r,a,1)
    p=(L-A-k*(a-l))/(1-k*k) if old else 2*s*(s*L+c*l)
    G=k*(a-k*p-l);g=rt(1-G*G)
    C=(c*c-s*s)*L-2*s*c*l;S2=(c*c-s*s)*l+2*s*c*L
    D=(s*b+n*B-k*(n*b-s*B))*c*c
    H=(k*(s*b+n*B)+n*b-s*B)*c*c
    x=H*G/g;X=x+d*C;h=H+d*S2
    T=X+y*L;U=h-y*l
    Y=k*(A-B)-(b-a)
    f=[l-r*p-Y+g,d if old else L-G-p-A,T+r*U-c,y*L+r*h+k*U-1,
       -k*H+s*a-m*A-d*C-y*L,-k*D+s*A+m*a-d*S2+y*l]
    return locals() if info else f
def enclose(k,old):
    t=(k.l+k.h)/(2*S)
    sol=solve(lambda v:sys(t,list(v),old),[.135,.16,.10,.04,.28,.09],tol=1.e-11)
    assert max(abs(sol.fun))<1.e-9
    v=sol.x
    def deriv(k,v):
        return [[a.d for a in sys(Jet(k),[Jet(z,int(i==j)) for j,z in enumerate(v)],old)] for i in range(6)]
    M=[[I(round(float(a)*S)) for a in row] for row in np.linalg.inv(np.array(deriv(t,v)).T)]
    y=[I(round(float(a)*S)) for a in v]
    k0=I((k.l+k.h)//2)
    f=sys(k0,y,old)
    g=[a.d for a in sys(Jet(k,1),[Jet(z) for z in y],old)]
    def mul(r,w):return sum(a*b for a,b in zip(r,w))
    d=[-mul(r,f)-mul(r,g)*(k-k0) for r in M]
    rad=2*max(max(abs(a.l),abs(a.h)) for a in d)+10000
    box=[a+I(-rad,rad) for a in y]
    cols=deriv(k,box)
    B=[[int(i==j)-mul(r,col) for j,col in enumerate(cols)] for i,r in enumerate(M)]
    assert all(2*sum(max(-a.l,a.h) for a in r)<S for r in B)
    res=[a+b+sum(c*I(-rad,rad) for c in r) for a,b,r in zip(y,d,B)]
    return res,box,B,M
def test(k,old=False,skip=False):
    v=enclose(k,old)[0]
    z=sys(k,v,old,True)
    l,A,n,d,y,m=v
    c,s,r,R,L,a,B,b,p,G,g,C,S2,D,H,x,X,h,T,U,Y=[z[j] for j in 'c s r R L a B b p G g C S2 D H x X h T U Y'.split()]
    if old:X=x;h=H;T=X+y*L;U=h-y*l
    elif not skip:assert d>0
    assert 0<l<s and 0<B<A<G<C and C>s and G<s and 0<S2<g and g>0 and a>0 and b>0
    assert (c*A-s*a)*g+(c*a+s*A)*G<0
    assert 0<H and 0<D and 0<n and 0<m and 0<y and 0<U and x+D>T
    assert p>A and Y>0
    if old and not skip:assert (G+A)*(G+A)+(g-Y)*(g-Y)<1
    assert (p+A)*(p+A)+(k*p-a)*(k*p-a)<1
    assert (p+A)*(p+A)+(k*p+b-a)*(k*p+b-a)<1
    assert (G+A)*(G+A)+Y*Y<1
    assert b>k*(A-B)
    gap1=gap(A,a,B,b)
    length=p+c*G+s*gap1
    assert length<1 and c+gap1/2<1
    pts=[(0,0),(x,H),(X,h),(T,U),(x+D,0)]
    def scores(u,v):
        return [[(i*u1+j*v1).l for i,j in pts] for u1,v1 in [(u+k*v,k*u-v),(-u+r*v,r*u+v),(-R*v,-R*u)]]
    def tri(u,v):return [(-u,-v),(c*u-s*v,s*u+c*v),(s*u+c*v,s*v-c*u)]
    assert D/s+H/c>1
    for i,(u,v) in enumerate([(G,-g),(C,-S2),(L,l)]):
        if old and i==1:continue
        for j,(u1,v1) in enumerate(tri(u,v)):
            assert sum(max(row) for row in scores(u1,v1))>S,('edge',i,j,k)
    for i in [0,2]:
        pairs=[scores(*tri(u,v)[i]) for u,v in [(A,a),(B,b)]]
        assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in pairs) for o in product(range(5),repeat=3))
    return length
def other(k,val,rows):
    c=1/rt(1+k*k);s=k*c;r=1/k;R=r+k
    C=rt((1+c)/2);F=s/(2*C)
    for i,(p,q,A,B,V,T) in enumerate(rows):
        assert min(p,q,A,B,V)>=0
        left=[(p,r*p),(B/c,0),(V*C/c,-V*F/c),(q,-k*q),(A/c,-A/s),(0,-T)]
        right=[(V*F*R,V*C*R),(B/c,B/s),(p,k*p),(A/c,0),(q,-r*q),(V*F/s,-V*C/s),(0,T-R*p-B/s)]
        for side,row in enumerate([left,right]):
            for e in range(len(row)):
                u=v=0
                for j in range(e,len(row)):
                    u+=row[j][0];v+=row[j][1]
                    late= (i>=2 if not side else i==1)
                    if j==len(row)-1:
                        if not late and e>(1 if side and i!=2 else 0):continue
                    elif e<(int(late) if not side else [0,2,0,1][i]):continue
                    assert (u*u+v*v)*val*val<(p+q+A+B+V)**2,(i,side,e,j,k)
def weights(k):
 t=np.degrees(np.arctan(k));rows=[]
 for l,h,L,H in [(0,t,0,t),(0,t,t,180),(t,180,0,t/2),(t,180,t/2,t)]:
    us=[0,180,t,t+180]+([t/2+180] if l else [])
    z=lp(t,l,h,L,H,us,False,'weights')
    rows.append([round(v*1.e6) for v in (z if l else [*z[:4],0,z[-1]])])
 return rows
def transition():
    k=I(52026164*10**7,52026166*10**7)
    for old in [True,False]:
        def sign(k,v,old):
            if not old:return v[3]
            z=sys(k,v,True,True)
            return z['p']-2*z['s']*(z['s']*z['L']+z['c']*z['l'])
        assert test(k,old,True)<conv(869)/1000
        v,box,B,M=enclose(k,old)
        if old:save=v
        else:assert all(x.l<y.l and y.h<x.h for x,y in zip(box,save))
        g=[a.d for a in sys(Jet(k,1),[Jet(z) for z in box],old)]
        def mul(r,w):return sum(a*b for a,b in zip(r,w))
        rhs=[-mul(r,g) for r in M]
        u=2*max(max(abs(z.l),abs(z.h)) for z in rhs)
        dx=[I(-u,u)]*6
        for _ in range(5):dx=[a+mul(r,dx) for a,r in zip(rhs,B)]
        assert sign(Jet(k,1),[Jet(a,b) for a,b in zip(v,dx)],old).d<0
        for p in [k.l,k.h]:
            x=I(p);w=enclose(x,old)[0]
            assert all(a.l<b.l and b.h<a.h for a,b in zip(box,w))
            assert sign(x,w,old)*(1 if p==k.l else -1)>0
    print('switch',k)
if __name__=='__main__':
 transition()
 for j in range(511,521):
    w=weights((j+.5)/1000)
    print(j,w,cover(lambda k:other(k,conv(869)/1000,w),j*S//1000,(j+1)*S//1000),flush=True)
 for old,l,u in [(False,51150000,52026164),(True,52026166,52030000)]:
    def check(k):assert test(k,old)<conv(869)/1000
    print(old,cover(check,l*10**7,u*10**7,1000))
