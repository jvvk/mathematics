"""Finite certificate for PROOF9.md. Run with assertions enabled, python-flint 0.9."""
from math import comb as C
from itertools import product, combinations
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
assert __debug__
K=range(9,19)
A={i:C(20,i)//19 for i in K}
def coefficients(Y):
    b={19:-1,20:1}
    for k in reversed(K):
        b[k]=-sum(C(20-k,i-k)*b[i]*Y.get(k,0)**(i-k) for i in range(k+1,21))
    return b
def five():
    for c in (0,1):
        for t in product(*[(-1,1) if k<=10 else (0,) if k==15 else (-1,0,1) for k in K]):
            y=dict(zip(K,t))
            b={20:1,19:-c,15:0,10:-1}
            for k in (18,17,16,14,13,12,11,9):
                b[k]=-sum(C(20-k,i-k)*b[i]*y[k]**(i-k) for i in range(k+1,21))%5
            s=y[10]
            if (1+3*b[16]+s*b[17]+b[18]-3*c*s-2*b[9]*s)%5==0:
                yield c,y
S=list(five())
assert C(20,9)//5%5==2
print('5-adic residue labels',len(S))
B={}; J={}; L={}; rows={}
for n in range(11):
    for I in combinations(K,n):
        b=coefficients(dict.fromkeys(I,1))
        if (sum(A[i]*b[i] for i in K)-1)%19:continue
        j=len(J);J[j]=I;B[j]=b
        rows[j]=[(c,y) for c,y in S if all(y[k]==c for k in I)]
        w=A.copy()
        for k in I:
            for i in range(k+1,19):w[i]-=w[k]*C(20-k,i-k)
        L[j]={k:-w[k]*(20-k)*b[k+1]%19 for k in K if k not in I and w[k]*b[k+1]%19}
        if rows[j]:
            assert b[min(I)]%19
            print(j,I,len(rows[j]),'linear',L[j])
            if j==3:assert w[17]%19 and w[16]%19
            if j==25:assert w[14]%19
assert len(J)==50
assert [j for j in J if rows[j]]==[0,1,3,4,6,7,11,14,16,19,22,25,28,33]
def compatible(j,groups):
    return [(c,y) for c,y in rows[j] if all(len({y[i] for i in g})==1 for g in groups)]
assert not compatible(19,[(10,14,18)])
assert not compatible(22,[(9,10,11,14,18)])
assert all(c==y[17]==0 for c,y in compatible(7,[(10,13,18)]))
assert all(y[17]!=0 for c,y in rows[33])
assert all(y[14]!=0 for c,y in rows[25])

def h(r,z,u=0,v=0):
    b={r:1}
    for k in reversed(range(9,r)):
        b[k]=-sum(C(20-k,i-k)*b[i]*{9:1,10:u,11:v}[k]**(i-k) for i in range(k+1,r+1))
    return sum((A[i]%19)*b[i]*z**(i-9) for i in b)
def H(r,z,u=0,v=0):
    return h(r,z,u,v)-h(r,1,u,v)*z**10
def linear(j,R,fixed):
    for t in product(*[[fixed[i]] if i in fixed else R for i in L[j]]):
        y=dict(zip(L[j],t))
        if sum(L[j][i]*y[i] for i in y)==0 and y.get(10,1)!=0:
            yield t
def net(j,Y,P,n):
    b={19:P([-1]),20:P.one()}
    for k in reversed(K):
        y=P.one() if k in J[j] else Y.get(k,P.zero())
        b[k]=-sum(C(20-k,i-k)*b[i]*y.pow_trunc(i-k,n) for i in range(k+1,21)).truncate(n)
    return b
def error(j,Y,P,n=3):
    b=net(j,Y,P,n)
    return sum(A[i]*b[i] for i in K)-1
def ring(d):
    F=fq_default_ctx(19,d,'s')
    P=fq_default_poly_ctx(F)
    return F,P,P.gen()
def roots(poly,F):
    R=poly.roots()
    assert poly.degree()==10 and len(R)==10
    return [a for a,e in R]+([] if poly(0)==0 else [F.zero()])

# Smallest centroid index 9 or 10
for r,d,js in [(9,2,[3,4,11,25,33]),(10,8,[0,1,14,16,28])]:
    F,P,q=ring(d)
    R=roots(H(r,q),F)
    for j in js:
        sol=list(linear(j,R,{9:F.one()}))
        print('linear count',j,len(sol))
        if j in (3,4,25,33):
            assert sol==[(0,)*len(L[j])]
        elif j==11:
            assert len(sol)==10 and all(x==y==-z for x,y,z in sol)
            for a,t in product(R,repeat=2):
                assert error(j,{10:q,12:q,18:-q+4*q*q,15:q*t,17:q*a},P)!=0
        elif j in (0,1,14,28):
            assert sol==[(1,)*len(L[j])]
        else:
            assert j==16 and len(sol)==11 and all(x==z==1 and y==t for x,y,t,z in sol)
            for a,t in product(R,repeat=2):
                assert error(j,{9:q,11:q*t,15:q*t,18:q,14:q*a},P)!=0
    if r==10:
        for j in (0,1):
            Y={i:q for i in L[j]}
            passed=[a for a in R if error(j,{**Y,17:q*a},P)==0]
            assert passed==([13] if j==0 else [])
        z=13
        dZ=-((5*z*z-275-(5-275)*z**10)*B[0][11]+(15-55)*B[0][10]*z**10*(z-1))*pow((15-10*(15-55)*z**9)*B[0][10],-1,19)%19
        assert dZ==7
        for a in R:assert error(0,{9:q,18:q,17:q*z+dZ*q*q,16:q*a},P,4)!=0
print('r=9,10 passed')

# Homogeneous tests, and enumeration for r=12
R0=fmpz_mod_poly_ctx(19);x=R0.gen()
def cleared(a,b,u,top):
    # b^11 H(a/b;u,a/b) or b^4 h(a/b;u,a/b)
    def form(z,t):
        m=-45*u**2*b+90*u*a
        n=-11*m+495*a-165*b
        return 5*n*t**3+15*m*z*t**2-45*a*z**2*t+18*b*z**3
    return form(a,b)*b**7-form(1,1)*a**10 if top else form(a,b)
assert h(11,1,x).gcd(h(11,x,x))==1
a=-h(12,1,x,0); b=h(12,1,x,1)+a
assert a.gcd(b)==1 and a.gcd(h(12,x,x,0))==1
assert (b*h(12,x,x,0)+a*(h(12,x,x,1)-h(12,x,x,0))).gcd(cleared(a,b,x,False))==1
print('homogeneous gcds all 1')
def pairs():
    a=-H(12,x,x,0);b=H(12,x,x,1)+a
    assert a.gcd(b)==x-1
    for label,poly in [('v0',a),('u1',H(12,x,1,x)),('rest',cleared(a,b,x,True))]:
        assert poly!=0
        for g,e in poly.factor()[1]:
            if label=='rest' and b%g==0:continue
            assert g.is_monic() and g.is_irreducible()
            if g.degree()>1:
                F=fq_default_ctx(modulus=g,var='s'); t=F.gen()
            else:
                F=fq_default_ctx(19,1,'s'); t=F(-int(g[0]))
            def ev(p):return F([int(c) for c in (p%g).coeffs()])
            u,v=(t,F.zero()) if label=='v0' else (F.one(),t) if label=='u1' else (t,ev(a)/ev(b))
            assert H(12,u,u,v)==0 and (v==0 or H(12,v,u,v)==0)
            yield label,F,u,v
counts={}
for label,F,u,v in pairs():
    P=fq_default_poly_ctx(F); q=P.gen()
    M=H(12,q,u,v)
    if M.degree()<10:continue
    counts.setdefault(label,[]).append(F.degree())
    w=-4*(10*v+4*q)
    assert (q*M).gcd(w*H(12,w,u,v))==q-v
    assert M.derivative()(v)!=0 and (v!=0 or M(0)!=0)
    Y={9:q,10:q*u,11:q*v,14:q*v,18:q*v}
    if error(22,Y,P)==0:
        assert u==v
        # The entire quadratic vanishes identically when these four slots coincide.
        for t in [0,1,2]:
            assert error(22,{9:q,10:t*q,11:t*q,14:t*q,18:t*q},P)==0
        assert u==1 or error(22,Y,P,4)!=0
print('r=12 orbit degrees',{k:sorted(ds) for k,ds in counts.items()})
# r=11.  One representative for each irreducible factor.
Q=H(11,x,x)
print('r=11 factors',Q.factor())
def test_double(a,b,c,P,q,T,R):
    # a,b,c are the residues of slots 12,15,17 for u=10.
    U=H(11,q,11)-T
    A0=h(11,1,10)
    B2=H(11,10+q,10+q)[2]
    D=-P([A0*10**10*9])[0]/B2
    assert B2==6 and D==14
    def slope(z):return -U(z)/T.derivative()(z)
    if a==b==0 and c==1:
        for da,db in product([0,slope(0)],repeat=2):
            assert 15+3*da-db+2*slope(1)!=0
        return
    assert a==b and a.frobenius()==c and a!=c and a.frobenius(2)==a
    assert 15+2*slope(a)+2*slope(c)==0
    def second(z):
        dz=slope(z)
        return -(T.compose(q+z)[2]*dz**2*D+U.derivative()(z)*dz*D+A0*z**10*(z-1))/T.derivative()(z)
    for t in R:
        assert error(6,{9:q,10:10*q,12:q*a,15:q*a,17:q*c,14:q*t},P)[2]+2*(second(a)+second(c))!=0

def test_ordinary(j,u,vec,P,q,T,R):
    U=H(11,q,u+1)-T
    A0=h(11,1,u)
    du=-A0*u**10*(u-1)/(T.derivative()(u)+U(u))
    Y={9:q,10:u*q+du*q*q}
    assert T(0)!=0
    for k,z in zip(list(L[j])[1:],vec):
        dz=-(U(z)*du+A0*z**10*(z-1))/T.derivative()(z) if z!=0 else 0
        Y[k]=q*z+q*q*dz
    if j==6:
        for t in R:assert error(j,{**Y,14:t*q},P)!=0
        return
    assert j==7 and u==12 and vec==(1,11)
    assert [(a,t) for a,t in product(R,repeat=2) if error(j,{**Y,12:a*q,17:t*q},P)==0]==[(12,0)]
    # The unique surviving quadratic assignment gives y12=y10, y13=q, y17=0.
    X=12+12*q+5*q*q; Z=11+4*q+8*q*q
    Y={9:q,10:q*X,12:q*X,13:q,18:q*Z}
    b=net(7,Y,P,5)
    def G(z):return sum(A[i]*b[i]*q**(i-9)*z**(i-9) for i in range(9,14))
    for z in (X,Z):
        assert (G(z)*(20-q)-G(P.one())*z**10*(20-q*z)).truncate(5)==0
    assert error(7,Y,P,4)==2*q**3

for g,m in Q.factor()[1]:
    assert g.is_irreducible()
    d=g.degree()
    F,P,q=ring({1:10,2:30,5:75}[d] if g!=x-1 else 8)
    gp=P([int(a) for a in g.coeffs()])
    assert len(gp.roots())==d
    u=gp.roots()[0][0]
    T=H(11,q,u);R=roots(T,F)
    assert u!=0 and (m==2 if u==10 else m==1)
    for j in [6,7,19]:
        solutions=list(linear(j,R,{10:u}))
        print('factor degree',d,'u',int(u) if d==1 else '*','case',j,'count',len(solutions))
        for sol in solutions:
            vec=sol[1:]
            if j==19:
                assert vec==(u,u) # impossible at 5
            elif j==7 and vec==(u,u):
                # y17=0 by the check at 5; y12 first contributes in degree two.
                def val(a):return error(j,{9:q,10:q*u,13:q*u,18:q*u,12:q*a},P)[2]
                poly=val(0)+10*(val(1)-val(-1))*q+(10*(val(1)+val(-1))-val(0))*q*q
                assert (T*q).gcd(poly)==1
            elif j==6 and vec[1] in (u,1):
                continue # y15 cannot be y10 or y9 at 5
            elif u==10:
                assert j==6
                test_double(*vec,P,q,T,R)
            else:
                test_ordinary(j,u,vec,P,q,T,R)
print('All multiplicity-nine checks passed.')
