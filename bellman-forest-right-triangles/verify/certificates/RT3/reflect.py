from check import *
from combined import combined
from scipy.optimize import root as solve
def system(k,v,m,out=False):
    c=1/rt(1+k*k);s=k*c;q=s*c
    u=v[0];w=rt(1-u*u)
    cb=s*w+c*u;sb=c*w-s*u # b=e-arcsin(u)
    if m==4:cg=v[2];sg=rt(1-cg*cg)
    else:cg=s*w-c*u;sg=c*w+s*u
    if m==0:n=0;x=1/(2*c*w)
    if m==1:n=v[1];x=(1-2*n*u*w)/(2*c*w)
    if m==2:n=u/(w*(1+w));x=(1-n*u)/(2*c)
    if m>=3:n=v[1];x=(1+n*(cg*c-sg*s))/(2*c)
    X=x-n*cg;H=n*sg
    h=(1-s*(c*X+s*H))/(c*c)
    D=c*x+s*h;mx=-c*D;my=s*D
    if m==4:
        D=c*x+s*H;mx=-c*D-s*s*X;my=s*D-q*X
    lx=(s*s-c*c)*x;ly=-2*q*x
    cd,sd=ang(-mx,h-my,1,-1)
    if m<3:ca,sa=ang(k*x+h,-3*x-k*h,0,1)
    else:ca,sa=cb,sb
    r1=ca*c+sa*s; r0=cd*c+sd*s
    v1=sa*c-ca*s; v0=sd*c-cd*s
    P1=s*(v1-v0);P2=s*(r0-r1)
    p=(sa-c*(v1-v0)+(P2 if m==4 else 0))/(c*c)
    Y=c*(r0-r1)+(c*c-s*s)*(ca-cb)-2*q*(sa-sb)
    J=(cb-q*p-Y-(P1 if m==4 else 0))/(2*c)
    K=2*u-s*p
    f=[J-K]
    if m==0:f=[J]
    if m==1:f+=[J]
    ox,oy=(mx,my) if m>=3 else (lx,ly)
    mt=(X-ox)*sb+(H-oy)*cb-1
    if m==3:f+=[mt]
    if m==4:f=[cg-c*J-c*(r0-r1),sg-p-s*J-c*(v1-v0),mt]
    return locals() if out else f
def symq(k,v,m,out=False):
    c=1/rt(1+k*k);s=k*c;q=s*c
    cb=v[0];sb=rt(1-cb*cb)
    cd=v[1] if m==6 else c*c-s*s
    sd=rt(1-cd*cd);p=sd/(c*c)
    ca=(cd-q*p)/2;sa=rt(1-ca*ca)
    J=(cb-k*(sb-sa))/c
    f=[p+s*J+k*(ca-cb)-sb]
    n=cb/(c*(1+sb))
    H=(k/c-n)*c*c
    D=1/c-k*H
    l=(k*D-ca/c)/sa
    X=(sa/c-l*ca-k*H)/2
    x=D-X
    # top corner (z,h), distance r to F
    r=(1-2*q*X-H)/(c*c*sd-q*cd)
    z=X-r*cd;h=H+r*sd
    if m==6:f+=[z]
    return locals() if out else f
def fun(k,v,m,out=False):
 if m==5:return combined(k,v,m,out)
 return (symq if m>=6 else system)(k,v,m,out)
def start(k,m):
 return {0:[.123],1:[.124,.03],2:[.15],3:[.2,.13],4:[.22,.29,.14],5:[.134,.134],6:[.09,.61],7:[.017]}[m]
def guess(k,m):
 sol=solve(lambda v:fun(k,list(v),m),start(k,m),tol=1.e-11)
 assert max(abs(sol.fun))<1.e-8
 return sol.x
def approx():
 for m,ks in [(0,[.278,.279]),(1,[.278,.28,.286,.287]),(2,[.286,.30,.34,.347,.348]),(3,[.346,.35,.36]),(4,[.37,.38,.40,.405]),(6,[.406,.41,.43,.46,.468]),(7,[.468,.4682,.46822])]:
    for k in ks:
        v=guess(k,m);z=fun(k,v,m,True)
        print(m,k,np.round(v,6),np.round([z[i] for i in ['x','n','J','p','cb','ca','cd','h','X','H']]+[z.get('z',0)],6))
if __name__=='__main__':approx()
# Krawczyk on v
def jetcols(k,y,m):
    return [[a.d for a in fun(Jet(k,0),[Jet(v,int(j==i)) for j,v in enumerate(y)],m)] for i in range(len(y))]
def enc(k,m,detail=False,scale=1):
    t=(k.l+k.h)/(2*S)
    v=guess(t,m)
    M=[[I(round(float(a)*S)) for a in row] for row in np.linalg.inv(np.array(jetcols(t,v,m)).T)]
    y=[I(round(float(a)*S)) for a in v]
    k0=I((k.l+k.h)//2)
    f=fun(k0,y,m)
    g=[j.d for j in fun(Jet(k,1),[Jet(a) for a in y],m)]
    def mul(r,w):return sum(a*b for a,b in zip(r,w))
    d=[-mul(r,f)-mul(r,g)*(k-k0) for r in M]
    rad=2*max(max(abs(a.l),abs(a.h)) for a in d)+10000
    rad*=scale
    box=[a+I(-rad,rad) for a in y]
    cols=jetcols(k,box,m)
    B=[[int(i==j)-sum(a*b for a,b in zip(r,col)) for j,col in enumerate(cols)] for i,r in enumerate(M)]
    assert all(2*sum(max(-a.l,a.h) for a in r)<S for r in B)
    res=[a+b+sum(c*I(-rad,rad) for c in r) for a,b,r in zip(y,d,B)]
    if detail:
        grad=[j.d for j in fun(Jet(k,1),[Jet(a) for a in box],m)]
        rhs=[-mul(r,grad) for r in M]
        rad2=max(max(abs(a.l),abs(a.h)) for a in rhs)*2
        der=[I(-rad2,rad2)]*len(y)
        for _ in range(6):
            der=[a+mul(r,der) for a,r in zip(rhs,B)]
        return box,res,der
    return res
def assess(k,m,skip=()):
    v=enc(k,m)
    a=fun(k,v,m,True)
    c,s,q,x,n,X,H,h,cd,sd,ca,sa,cb,sb,p,J=[a[j] for j in 'c s q x n X H h cd sd ca sa cb sb p J'.split()]
    if m<2:J=conv(0)
    assert min(s.l,x.l,h.l,X.l,cb.l,sb.l,cd.l,sd.l,p.l)>0
    if m>=2 and 'J' not in skip:assert J>0
    if m and 'n' not in skip:assert n>0
    pts=[(0,h),(X,H),(-X,H),(x,0),(-x,0)]
    tests=[]
    if m==5:
        ce,se,U,V,mx,my=[a[j] for j in ['ce','se','U','V','mx','my']]
        if '45' not in skip:assert ca>cb
        if '56' not in skip:assert cd>ce
        assert 0<cb<s and 0<ca<s<ce and sa>0 and 0<se<1 and sd>2*q and a['l']>0 and H>0
        assert 2*se*ce*s>(se*se-ce*ce)*c
        assert (ca*ca-sa*sa)*s+2*ca*sa*c<0
        for Z,T in [(-x,-2*k*x),(-x-k*h,k*x),((s*s-c*c)*x,-2*q*x)]:
            for G,F in [(cd,sd),(ce,se)]:
                assert (mx-Z)*F+(my-T)*G>(0 if T<0 and Z>-x else 1/c-1)
        assert cd+q*p<1 and p+s*J<1
        pos=se-sd+s*U+s*s*p+s*J+k*(ca-cb)
        neg=sb-p-s*J
        assert cd*cd+pos*pos<1 and cd*cd+neg*neg<1
        Y=k*(ca-cb)-(sb-sa)
        assert c*((sa*sa-ca*ca)*s-2*ca*sa*c)>gap(ca,sa,cb,sb)
        A,B,C,D=cd,sd,ce,se
    elif m<6:
        u,w,cg,sg,mx,my,lx,ly,P1,P2=[a[j] for j in 'u w cg sg mx my lx ly P1 P2'.split()]
        assert 0<u<1 and w>0 and 0<cg<s<cb<cd and sg>0 and sd>s
        assert (X-a['ox'])*cb-(H-a['oy'])*sb>0
        if m<=2:
            assert cd>ca and sa>0
            if 'ab' not in skip:assert ca>cb
        if m<=3:
            assert (sd*sd-cd*cd)*c>2*sd*cd*s
        if m>=3 and 'ab' not in skip:
            assert (mx-lx)*sb+(my-ly)*cb>0 and my>ly
            assert (mx-lx)*sd+(my-ly)*cd>0
        if m<=3:
            assert 2*x*sd>1/(c*(1+c))
            assert (x+k*h)*sd+(h-k*x)*cb>1/(c*(1+c))
            assert h>k*x
        else:
            assert sd>2*q and 2*sb*cb*s>(sb*sb-cb*cb)*c
            for U,V in [(-x,-2*k*x),(-x-k*h,k*x)]:
                for G,F in [(cd,sd),(cb,sb)]:
                    assert (mx-U)*F+(my-V)*G>1/c-1,('centers',m,k)
        # lower
        assert cd+q*p+(P1 if m<=3 else 0)<1 and p+s*J<1
        if m==0 and 'K' not in skip:assert a['K']>0
        if m>0:tests.append((-cg,-sg))
        if m==1 and 'e' not in skip:assert 2*c*x+n*u>1
        hor=cd+(P1 if m<=3 else 0)
        pos=sb-sd+P2+(s*s*p+s*J)
        neg=sb-c*c*p+P2
        assert hor*hor+pos*pos<1 and hor*hor+neg*neg<1
        A,B,C,D=cd,sd,cb,sb
    else:
        r,z,l=a['r'],a['z'],a['l']
        if m==6:z=conv(0)
        if m==7 and 'z' not in skip:assert z>0
        assert r>0 and l>0 and n>0 and H>0 and x>X and 0<cb<ca<s<cd and sd>s and sb>sa
        assert (ca*ca-sa*sa)*s+2*ca*sa*c<0
        pts=[(z,h),(-z,h)]+pts[1:]
        if m==7:
            tests.extend([(-conv(1),conv(0)),(c,s),(s,-c)])
        # lower
        if m==6 and 'z' not in skip:assert cd+q*p<1
        Y=k*(ca-cb)-(sb-sa)
        assert Y>0 and (2*ca-c*J)*(2*ca-c*J)+(sa-Y)*(sa-Y)<1 and s*J+p<1
        pos=s*s*p+s*J+Y+sb-sa
        assert cd*cd+pos*pos<1 and cd*cd+k*k*(ca-cb)*(ca-cb)<1
        A,B,C,D=ca,sa,cb,sb
    L=2*(p+J+gap(A,B,C,D)/(c if m>=6 else 1))
    if m==5:L+=2*gap(ca,sa,cb,sb)/c
    assert 0<L<conv(218)/100 and q*L<1
    # orientation tests
    tests.append((-c,-s))
    def scores(U,V):
        return [[(i*U1+j*V1).l for i,j in pts] for U1,V1 in [(q*U+s*s*V,s*s*U-q*V),(-q*U+c*c*V,c*c*U+q*V),(-V,-U)]]
    def tri(G,F):return [(-G,-F),(c*G-s*F,s*G+c*F),(s*G+c*F,s*F-c*G)]
    if m<6:
        if 0<m<5:
            tests+=tri(cg,sg)[1:]+tri(cg,-sg)
            if '45' in skip:del tests[2]
    else:
        for j in [1,-1]:tests+=tri(cd,j*sd)
        if '56' in skip:del tests[1]
    for i,(U,V) in enumerate(tests):
        assert sum(max(row) for row in scores(U,V))>S,('test',i,m,k)
    from itertools import product
    for j in [1,-1]:
        for i in ([2] if m<6 else ([0,2] if j==1 else [0,1,2])):
            rows=[scores(*tri(G,j*F)[i]) for G,F in [(A,B),(C,D)]]
            assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),('arc',j,i,m,k)
    if m==5:
        for j in [1,-1]:
            for i in ([0,2] if j==1 else [0,1,2]):
                rows=[scores(*tri(G,j*F)[i]) for G,F in [(ca,sa),(cb,sb)]]
                assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),('extra',j,i,m,k)
    return L
