"""Integer bound on (q_n - lambda q_{n-1}) / c_{n-1}."""
from exact import F, isqrt, fac, root_up, gamma2, D
lam=F(4,5)
from math import comb
def cap(a,n,b,m):
    # w=m, threshold squared 4(1-m^2)/((n-2)m^2)
    z=4*(1-m*m)/((n-2)*m*m)
    if z>=1:return F(0)
    x=root_up(z,2)-F(1,D)
    assert a in (8,9,10)
    def integral(i):
        return sum((-1)**j*comb(3,j)*(1-x**(2*i+2*j+1))/(2*i+2*j+1) for j in range(4))
    if a==8:
        H=F(16*100000,5*314159)*sum((-1)**j*comb(2,j)*(1-x**(2*j+1))/(2*j+1) for j in range(3))
    elif a==9:
        H=F(35,32)*integral(0)
    else:
        H=F(128*100000,35*314159)*(integral(0)-integral(1)/2-integral(2)/8)
    return min(F(1),b*H)

def ceil(x):return -((-x)//1)

def ray_table(n,a,b,A,M=512,K=1024):
    # w, s, fraction of radius
    e=7*n-6*a-12
    assert e>=0 and K%M==0
    B=n
    J=0
    Q=K*K
    C=A*A*F(D*D,M*M)
    lc=lam**2*D**2
    tail=ceil(D*A/root_up(F(10)**(b+1),2)*2) # crude factor 2
    assert tail**2*10**(b+1)>=D**2*A**2
    for i in range(M):
        w=i*(K//M)
        pos=C*(M*M-i*i)*Q**(b+1)
        neg=lc*(2*Q)**n
        def val(t):
            return isqrt(pos.numerator//(pos.denominator*t**(b+1)))+1-isqrt(neg.numerator//(neg.denominator*(Q+t)**n))
        L=[]
        for j in range(3*K):
            t=Q+2*w*j+j*j
            u=Q+2*(w+K//M)*(j+1)+(j+1)**2
            z=isqrt(neg.numerator//(neg.denominator*(Q+t)**n))+1
            L.append(max(val(t),val(u))+1+z*n*(n+2)*(u-t)**2//(32*(Q+t)**2))
        costs=[]
        for k in (0,n-2):
            d=w*(B-k)
            v=d**b
            H=tail
            acc=0
            for z in L:
                d+=B
                V=d**b
                acc+=z*(V-v)
                if acc>H*V:H=acc//V+1
                v=V
            costs.append(ceil(D*root_up(F(H,D)**7,6)))
        p=cap(a,n,b,F(i+1,M))
        U=costs[0]+max(0,costs[1]-costs[0])*p
        J+=((i+1)**a-i**a)*ceil(U*root_up((1-F(i,M)**2)**e,12))
    return F(J,D*M**a)
def excess(n):
    lo,hi = F(314159,100000),F(314160,100000)
    total = 0
    for s in (0,1):
        a,b = (n//2,(n-1)//2)[::1-2*s]
        A = root_up(2**(n-1)*gamma2(a+1,hi)*gamma2(b+1,hi)/
                    (4*lo*gamma2(n,lo)),2)
        I = ray_table(n,a,b,A)
        u,v = s,b+1-a-s
        G = lambda i: fac(i-1)
        S = F(4**(a+4*a*(a-1)+7*(u+v)*a+7*u*v),fac(a)*fac(b)**7)
        for j in range(a):
            S *= F(G(1+7*u+4*j)*G(1+7*v+4*j)*G(1+4*(j+1)),
                   G(2+7*(u+v)+4*(a+j-1))*G(5))
        ball2 = hi**a/gamma2(a+2,lo)
        if n%2==0 and s==0:
            ball2 *= 2
        total += root_up(S*I**6*ball2**3,7)/2**(n//2)
    return total

if __name__=='__main__':
    for n in range(18,22):
        U=excess(n)
        print(n,ceil(U*10**18),ceil(U/(1-lam)*10**18),flush=True)
