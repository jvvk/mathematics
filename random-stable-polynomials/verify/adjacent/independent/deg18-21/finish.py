def need(ok):
    # explicit check, kept under python -O
    if not ok:
        raise SystemExit("FAIL: check failed")
from fractions import Fraction as F
from math import comb,isqrt
def read(name):
    result={}
    for row in open(name):
        n,f,h,l,r=map(int,row.split())
        need(l<=r)
        result[n,f,h]=(F(l),F(r))
    need(len(result)==80)
    return result
def mul(A,B):
    C=[F(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def root(x):
    y=F(isqrt(int(x*10**16)),10**8)
    need(y*y<=x<(y+F(1,10**8))**2)
    return y
def lower(n,M,d=4):
    total=0
    for j in range(d+1):
        # z^-d (-1)^(d-j) (1+z)^2j (1-z)^(2d-2j)
        a=mul([comb(2*j,k) for k in range(2*j+1)],[(-1)**(k+d-j)*comb(2*d-2*j,k) for k in range(2*d-2*j+1)])
        need(a==a[::-1])
        a=a[d:d+1]+[2*x for x in a[d+1:]]
        mu=[]
        for h in range(4):
            mu.append([sum(w*M[n,f,h][i if w>=0 else 1-i] for f,w in enumerate(a)) for i in [0,1]])
        x,y,z,t=[(l+r)/2 for l,r in mu]
        disc=x*z-y*y
        need(disc>0)
        S=(x*t-y*z)/disc
        P=(y*t-z*z)/disc
        gap=root(S*S-4*P)
        r,s=[root((S+i*gap)/2) for i in (-1,1)]
        need(0<r<s)
        H=[0]*4
        for u,v in [(r,s),(s,r)]:
            A,B=u*u,v*v
            value=u**(-n)
            deriv=-F(n,2*A)*value
            slope=deriv-2*value/(A-B)
            basis=mul([-B,1],[-B,1])
            C=mul(basis,[value-A*slope,slope])
            H=[p+q/(A-B)**2 for p,q in zip(H,C)]
        for u in (r,s):
            need(sum(H[i]*u**(2*i) for i in range(4))==u**-n)
            need(sum(i*H[i]*u**(2*i-2) for i in range(1,4))==-F(n,2)*u**(-n-2))
        total+=F(comb(d,j),4**d)*sum(min(c*l,c*b) for c,(l,b) in zip(H,mu))
    return total//1
T={18:926,19:922,20:987,21:988}
def row(n,L,U):
    q=800-((-1000*U)//L)
    if not (L>0 and q<=T[n]):
        raise SystemExit(f"FAIL: degree {n}: ratio bound {q}/1000 exceeds {T[n]}/1000")
    return (n,L,U,L-5*U,q)
auth=read("../../deg18-21/moments.txt")
ind=read("reverse.txt")
for key,(l,r) in ind.items():
    a,b=auth[key]
    need(a*10**6<=l<=r<=b*10**6)
print('contained',len(ind),'of which cubic',sum(h==3 for n,f,h in ind))
print("unpartitioned",lower(21,auth,0))
print("n L U L-5U rounded")
seen=[]
for line in list(open("../../deg18-21/certificate.txt"))[1:]:
    n,l,u,q=map(int,line.split())
    seen.append(n)
    a=row(n,lower(n,auth),u)
    need(a[1]==l and a[-1]==q)
    print(*a)
need(seen==[18,19,20,21])
print('independent')
seen=[]
for line in open("upper.txt"):
    n,u=map(int,[line.split()[i] for i in (0,-1)])
    seen.append(n)
    print(*row(n,lower(n,ind)//10**6,u))
need(seen==[18,19,20,21])
