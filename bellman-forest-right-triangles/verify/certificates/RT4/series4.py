"""Certified enclosure for the central series and value. Usage e.g.
PYTHONPATH=round3:. python3 -B series4.py 0.367 800
"""
from central import *
from fractions import Fraction
def matrices(k,m):
    c=1/rt(1+k*k);s=k*c;q=s*c;a=rt((1-s)/2);b=rt((1+s)/2)
    h=m//8
    w=np.arange(-h,h+1)/m
    obj=np.r_[1,1,np.hypot(1,w)]
    rx=np.r_[0,c,c*(a+b*w)];ry=np.r_[1,s,c*(b-a*w)]
    X=np.r_[q,2*c,rx[2:]];Y=np.r_[c*c,0,ry[2:]]
    fx=np.r_[q,2*c,2*(b+a*w)];fy=np.r_[c*c,0,w*0]
    v=np.arange(m+1)/m
    rows=[];rhs=[]
    for x,y in [(rx,ry),(X,Y),(fx,fy)]:
        for u,z in [(x,y),(y,x)]:
            rows.append(v[:,None]*u+z);rhs.append(np.hypot(1,v))
    A=(a-b*w[:,None])*X+(b+a*w[:,None])*Y
    A[:,2:]+=np.maximum(0,w-w[:,None])+s*np.maximum(0,-w-w[:,None])
    return np.vstack([*rows,A]),np.concatenate([*rhs,np.hypot(1,w)]),obj
def evaluate(k,m):
    assert m%200==0 and m>=200 and conv(36315)/100000 < k and k < conv(37151)/100000
    A,B,g=matrices((k.l+k.h)/(2*S),m)
    z=linprog(-g,A,B,options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    assert z.success
    c=1/rt(1+k*k);s=k*c;q=s*c;a=rt((1-s)/2);b=rt((1+s)/2)
    h=m//8
    w=[conv(j)/m for j in range(-h,h+1)]
    W=[1,1]+[rt(1+v*v) for v in w]
    rx=[0,c]+[c*(a+b*v) for v in w];ry=[1,s]+[c*(b-a*v) for v in w]
    X=[q,2*c]+rx[2:];Y=[c*c,0]+ry[2:]
    fx=[q,2*c]+[2*(b+a*v) for v in w];fy=[c*c,0]+[0]*len(w)
    # Upper via nonnegative linear combination of LP rows and sum bound.
    C=[-v for v in W];D=conv(0)
    for i,weight in enumerate(-z.ineqlin.marginals):
        t=I(max(0,round(float(weight)*S)))
        if t.l==0:continue
        j,l=divmod(i,m+1)
        if j<6:
            x,y=[(rx,ry),(X,Y),(fx,fy)][j//2]
            if j%2:x,y=y,x
            v=conv(l)/m
            row=[v*r+p for r,p in zip(x,y)]
        else:
            j=i-6*(m+1);v=w[j]
            extra=[0,0]+[conv(max(0,r-j))/m+s*max(0,2*h-r-j)/m for r in range(2*h+1)]
            row=[x*(a-b*v)+y*(b+a*v)+d for x,y,d in zip(X,Y,extra)]
        D+=t*rt(1+v*v)
        C=[r+t*p for r,p in zip(C,row)]
    upper=D+I(2*max(0,-min(conv(u).l for u in C)))
    # Lower via the finite suffix program, normalizing to the largest norm.
    sol=[I(max(0,round(float(t)*S))) for t in z.x]
    x,y=dot(rx,sol),dot(ry,sol)
    norms=[rt(x*x+y*y)]
    x,y=dot(X,sol),dot(Y,sol)
    norms.append(rt(x*x+y*y))
    for j in range(2*h,-1,-1):
        v=w[j];mass=sol[2+j]+s*sol[2+2*h-j]
        x+=mass*(b+a*v);y-=mass*(a-b*v)
        norms.append(rt(x*x+y*y))
    lower=dot(W,sol)/I(max(u.h for u in norms))
    return 2*q*I(lower.l,upper.h)
if __name__=='__main__':
 cases=[(str(k/10000),m) for k in [3632,3650,3673,3700,3715] for m in [200,800]]
 if len(sys.argv)>1:cases=[(sys.argv[1],int(sys.argv[2]))]
 for st,m in cases:
    v=Fraction(st);k=conv(v.numerator)/v.denominator
    z=evaluate(k,m)
    print(st,m,z.l,z.h,'* 10^-15',flush=True)

