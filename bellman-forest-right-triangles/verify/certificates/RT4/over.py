from check import *
from scipy.optimize import root as find
def mul(a,b):
 x,y=a;u,v=b
 return x*u-y*v,x*v+y*u
def neg(a):return a[0],-a[1]
def scale(d,a):return (d*a[0],d*a[1])
def add(*args):return tuple(sum(z) for z in zip(*args))
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def N(v):return v[1],v[0]
def e(v):return neg(v)
def run(k,v,sig=1,tail=True,info=False):
 z,cg,p,J,n,m,l,o=v[:8]
 if tail in (1,3):tand,rr=v[8:]
 else:rr=0
 c=1/rt(1+k*k);s=k*c;q=s*c
 M=rt((1-s)/2),rt((1+s)/2)
 t=(c,s);E=(s,c);g=cg,rt(1-cg*cg)
 # tan((b-a)/2)=s sin 2a/(1-s cos 2a)
 def tan(u):
    w=1/rt(1+u*u);return w,w*u
 A0=tan(sig*z);aa=mul(A0,A0)
 h0=tan(s*aa[1]/(1-s*aa[0]))
 B0=mul(A0,mul(h0,h0));C0=mul(aa,B0)
 if tail==2:
    ql,qb,qc,L2=v[8:]
    l0=tan(sig*ql);B0=tan(sig*qb);C0=tan(sig*qc)
    i=mul(M,neg(l0));ii=mul(M,l0)
 if tail==3:B0=C0=A0
 D0=tan(sig*tand) if tail in (1,3) else C0
 A,B,C,D=[mul(M,f) for f in (A0,B0,C0,D0)]
 a,b,j,d=[mul(M,neg(f)) for f in (A0,B0,C0,D0)]
 # dual
 def ints(U,V):
    i0,j0=mul(U,neg(t));i1,j1=mul(V,neg(t))
    return i0-i1,j1-j0
 I,J1=add(scale(sig/s,ints(A,B)),scale(sig,ints(C,D)))
 if tail==2:I,J1=add((I,J1),scale(sig,ints(a,i)))
 gx,gy=g
 f=[gx-c*J-c*I,gy-p-s*J-c*J1]
 last=D if sig==1 else (C if tail==3 else b)
 slack=(0,0) if sig==1 else scale(s,sub(e(j),e(d)))
 f+=list(sub(add(e(g),scale(s*p+J,N(E)),slack),e(last)))
 x=(1+n*(cg*c-g[1]*s))/(2*c)
 X,H=sub((x,0),scale(n,e(g)));h=(1-q*X-s*s*H)/(c*c)
 T=(0,h);F=(X,H)
 L,R=(T,F) if sig==1 else (F,T)
 # from L first tangent at b, arc to a, tangent l to K then tangent o to C then last tangent rr
 U=add(L,scale(sig*m,e(b)),scale(-1/s,N(b)))
 K=add(U,scale(1/s,N(a)),scale(sig*l,e(a)))
 if tail==2:
    f+=list(sub(add(scale(s,sub(e(ii),e(A))),scale(1/s,sub(e(A),e(B)))),sub(e(i),e(C))))
    U2=sub(K,N(a))
    K=add(U2,N(i),scale(sig*L2,e(i)))
 if tail==3:K=L
 V=add(K,scale(sig*o,e(C)),scale(-1,N(C)))
 end=add(V,N(D),scale(sig*rr,e(D)))
 f+=list(sub(end,R))
 # G(v)=h(v)+s h(w-v)+c*x*sin(v-t)
 def flip(P):return s*P[0]+c*P[1],c*P[0]-s*P[1]
 O=(c*c*x,-q*x)
 if tail==3:f+=[m,l]+list(add(V,scale(s,flip(L)),O))
 else:f+=list(add(K,scale(s,flip(U)),O))
 if tail==2:f+=list(add(U2,scale(s,flip(K)),O))
 if tail==1:f+=[m-z/s,o-z]
 return locals() if info else f
def guess(k,sig,tail):
 v=[.011,.14,.89,.11,.2,.15,.22,.12]
 if sig<0:v=[.01,.12,.9,.11,.28,.12,.19,.14]
 if tail in (1,3):v+=[.05,.16]
 if tail==2:v=[.017,.14,.9,.107,.205,.11,.02,.69,.007,.036,.062,.02] if sig==1 else [.017,.14,.91,.12,.23,.49,.02,.2,.008,.036,.062,.02]
 sol=find(lambda v:run(k,list(v),sig,tail),v,tol=1e-11)
 assert max(abs(sol.fun))<1e-7
 return sol.x
def num(k,sig,tail):
 v=guess(k,sig,tail);z=run(k,v,sig,tail,True)
 print(round(np.degrees(np.arctan(k)),3),np.round(v,5),round(np.degrees(np.arctan2(*z['C0'][::-1])),3))
if __name__=='__main__':
 for sig in [1,-1]:
    for tail in [True,False]:
        for t in ([19.42,19.45,19.55,19.65,19.75,19.8,19.85,19.9,19.95,20] if sig==1 else [20.25,20.4,20.5,20.6,20.7,20.8,20.9]):
            try:num(np.tan(np.radians(t)),sig,tail)
            except Exception as exc:print(t,exc)

