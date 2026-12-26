import sys
def need(ok,msg):
    # explicit check, kept under python -O
    if not ok:
        print(f"FAIL: {msg}",file=sys.stderr,flush=True)
        sys.exit(1)
from fractions import Fraction as F
from math import comb,isqrt
def interpolate(n,mu):
    # form monic quadratic orthogonal against 1 and x for midpoint moments
    a,b,c,d=[F(x+y,2) for x,y in mu]
    B=(b*c-a*d)/(a*c-b*b)
    C=-(c+B*b)/a
    def approx(x):
        return F(isqrt(x.numerator*10**16//x.denominator),10**8)
    delta=approx(B*B-4*C)
    r=approx((-B-delta)/2)
    s=approx((-B+delta)/2)
    need(0<r<s,f"degree {n}: interpolation nodes not ordered")
    x,y=r*r,s*s
    a=r**(-n)
    b=-F(n,2)*a/x
    c=(s**(-n)-a-b*(y-x))/(y-x)**2
    d=(-F(n,2)*s**(-n)/y-b-2*c*(y-x))/(y-x)**2
    H=[a-b*x+c*x*x-d*x*x*y,b-2*c*x+d*(x*x+2*x*y),c-d*(2*x+y),d]
    return sum(h*w[h<0] for h,w in zip(H,mu))

mom={}
for row in open('moments.txt'):
    n,f,h,x,y=map(int,row.split())
    need(x<=y,f"moment interval ({n},{f},{h}) has lower end above upper end")
    need((n,f,h) not in mom,f"moment ({n},{f},{h}) listed twice")
    mom[n,f,h]=(x,y)
def lower(n,l):
    tot=0
    for j in range(l+1):
        # (2+z+1/z)^j (2-z-1/z)^(l-j)
        K=[1]
        for i in range(l):
            v=1 if i<j else -1
            K=[v*x+2*y+v*z for x,y,z in zip(K+[0,0],[0]+K+[0],[0,0]+K)]
        mu=[]
        for h in range(4):
            mu.append([sum(v*mom[n,abs(i-l),h][k^(v<0)] for i,v in enumerate(K)) for k in [0,1]])
        tot+=comb(l,j)*interpolate(n,mu)/4**l
    return tot
if __name__=='__main__':
    need(sorted(mom)==[(n,f,h) for n in range(18,22) for f in range(5) for h in range(4)],"moments.txt must hold n=18..21, f=0..4, h=0..3")
    U={int(r.split()[0]):int(r.split()[1]) for r in open("caps.txt")}
    print("n floor(L*10^18) ceil(U*10^18) ceil(ratio_upper*1000)")
    T={18:926,19:922,20:987,21:988}   # Theorem 4(a): q_n/q_(n-1) <= T[n]/1000
    need(sorted(U)==list(range(18,22)), "caps.txt must cover degrees 18-21")
    for n in range(18,22):
        L=lower(n,4)//1
        bound=800+(1000*U[n]+L-1)//L   # ceil(1000 (4/5 + U/L))
        if not (0<L and bound<=T[n]):
            print(f"FAIL: degree {n}: ratio bound {bound}/1000 exceeds {T[n]}/1000", file=sys.stderr, flush=True)
            sys.exit(1)
        print(n,L,U[n],bound)
