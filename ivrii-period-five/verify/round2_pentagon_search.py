"""Exact local extension search. Vertex numbers 0--4. Parameter p=f_4'''/6."""
from fractions import Fraction as R
from itertools import combinations,product
import sympy as S

I=range(5)
def det(v,w): return v[0]*w[1]-v[1]*w[0]
def dot(v,w): return sum(a*b for a,b in zip(v,w))
def inverse(A):
    return [[R(int(v.p),int(v.q)) for v in row] for row in S.Matrix(A).inv().tolist()]
def mv(A,w): return [dot(row,w) for row in A]
def conv(f,g,k):
    return sum(f[j]*g[k-j] for j in range(k+1))
def mul(f,g): return [conv(f,g,k) for k in range(len(f))]
def jet(f,Y):
    x=[0]*len(Y)
    for a in f[::-1]:
        x=mul(x,Y)
        x[0]+=a
    return x

def test(dirs,steps,h,g):
    t=list(map(R,dirs))
    q=[a*a for a in t]
    Y=list(map(R,steps))
    Y.append((q[4]*sum(Y)-dot(q,Y))/(q[3]-q[4]))
    Y.append(-sum(Y))
    X=[v*a for v,a in zip(Y,q)]
    assert sum(X)==sum(Y)==0 and all(Y) and all(q[i]!=q[i-1] for i in I)
    s=[t[i-1]*t[i] for i in I]
    b=[(1/t[i-1]-1/t[i])/2 for i in I]
    c=[(s[i]-q[i])*(s[(i+1)%5]-q[i])/(4*t[i]**3*Y[i]) for i in I]
    v=[(R(1),R(0)),(R(0),R(1)),(-c[0]/c[1],R(h)),None,(R(g),-c[0]/c[4])]
    v[3]=mv(inverse([[-v[2][1],v[2][0]],[v[4][1],-v[4][0]]]),[c[0]/c[2],c[0]/c[3]])
    if not all(det(a,d) for a,d in combinations(v,2)): return None
    H=[[0]*5 for i in I]
    f=[[0,a] for a in s]
    for i in I:
        j=(i+1)%5
        H[i][j]=H[j][i]=c[i]
        k=0 if v[i][0] else 1
        H[i][i]=-(c[i-1]*v[i-1][k]+c[i]*v[j][k])/v[i][k]
        diag=-sum((s[i]-q[l])**2/(4*t[l]**3*Y[l]) for l in [i-1,i])
        f[i].append((H[i][i]-diag)/(2*b[i]))
    for w in zip(*v): assert not any(mv(H,w))
    minor=inverse([row[2:] for row in H[2:]])
    # Evaluate perimeter and actual gradient on formal rays y_i(z)=y_i(0)+A_i(z).
    def evaluate(A,n):
        B=[jet(row,aa) for row,aa in zip(f,A)]
        slopes=[jet([j*r for j,r in enumerate(row)][1:],aa) for row,aa in zip(f,A)]
        L=[]; mom=[]
        for i in I:
            j=(i+1)%5
            dx=[X[i]]+[B[j][k]-B[i][k] for k in range(1,n+1)]
            dy=[Y[i]]+[A[j][k]-A[i][k] for k in range(1,n+1)]
            l=[t[i]*Y[i]]+[0]*n
            px=[0]*n; py=[0]*n
            for k in range(1,n+1):
                l[k]=(conv(dx,dy,k)-conv(l,l,k))/(2*l[0])
            for k in range(n):
                px[k]=(dy[k]/R(2)-conv(px,l,k))/l[0]
                py[k]=(dx[k]/R(2)-conv(py,l,k))/l[0]
            L.append(l[n]); mom.append((px,py))
        def one(j,i): return conv(slopes[i],mom[j][0],n-1)+mom[j][1][n-1]
        return sum(L),[one(i-1,i)-one(i,i) for i in I]
    # Solve critical equations for y_2,y_3,y_4. At order n get n+1 scalar constraints.
    def run(param,check):
        for row in f: del row[3:]
        rays=[[ [R(0),a+k*d] for a,d in v] for k in range(7)]
        ob=[]
        for n in range(2,7):
            for ray in rays:
                for r in ray: r.append(R(0))
            vals=[evaluate(ray,n) for ray in rays]
            if n==2:
                assert all(l==0 and not any(gr) for l,gr in vals)
                continue
            size=min(n+1,5)
            coeff=[[b[i]*r[i][1]**n for i in I] for r in rays]
            rhs=[-l for l,gr in vals]
            extra=[param] if n==3 else []
            sol=mv(inverse([row[:size] for row in coeff[:size]]),
                   [u-dot(row[size:],extra) for u,row in zip(rhs[:size],coeff)])+extra
            for i in I: f[i].append(sol[i])
            err=[dot(row,sol)-u for row,u in zip(coeff,rhs)]
            assert not any(err[:size])
            ob.extend(err[size:n+1])
            for ray,(l,gr),e in zip(rays,vals,err):
                gr=[gr[i]+n*b[i]*sol[i]*ray[i][1]**(n-1) for i in I]
                corr=mv(minor,[-r for r in gr[2:]])
                for a,d in zip(ray[2:],corr): a[n-1]=d
                if check:
                    new,post=evaluate(ray,n)
                    assert new==e and not any(post[2:])
                    if n<=4: assert new==0 and not any(post)
        return ob
    # Reduced coefficients have parameter degree <= n-2 by order bookkeeping.
    data=[run(R(i),i==0) for i in range(6)]
    p=S.Symbol('p')
    polys=[]
    for d,col in zip((3,4,4),zip(*data)):
        poly=S.Poly(S.interpolate(list(enumerate(col[:d+1])),p),p,domain=S.QQ)
        assert all(poly.eval(i)==r for i,r in enumerate(col))
        polys.append(poly)
    common=polys[0].gcd(polys[1]).gcd(polys[2])
    return [poly.degree() for poly in polys],common.as_expr()
cases=[((1,2,3,4,5),(1,1,1)),((1,-3,2,-5,4),(2,-1,3)),((2,1,-4,-3,5),(-2,3,1))]
ran=0
for dirs,steps in cases:
    for h,g in product((-1,1),repeat=2):
        res=test(dirs,steps,h,g)
        print(dirs,steps,h,g,res,flush=True)
        # every case must run (no degenerate skip) and the obstruction gcd must be constant
        assert res is not None, "case skipped"
        assert S.sympify(res[1]).is_number and res[1]!=0, "nonconstant obstruction gcd"
        ran+=1
assert ran==12
