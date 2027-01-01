from over import *
def dot(U,V):return U[0]*V[0]+U[1]*V[1]
def runD(k,v,mode,info=False):
 z,u,ca=v[:3]
 if mode==-1:u=0*k
 c=1/rt(1+k*k);s=k*c;q=s*c;t=c,s;e0=s,c
 w=rt(1-z*z);B=mul(e0,(w,-z));F=mul(e0,(w,z))
 if mode<2:F=B
 d=z/(w*(1+w)) if mode>=2 else 0
 if mode>=5:d=v[6]
 J=z*2 if mode>=2 else 0
 length=(1-d*z)/c if mode>=2 else 1/(c*w)
 if mode>=3:
    v0,d0=v[3:5]
    rw=rt(1-v0*v0);R=mul(e0,(rw,-v0));G=mul(e0,(rw,v0))
 else:d0=0;v0=0
 x=(length+k/(1+c)-d0*v0/c)/2;y=length-x;h=(1-s*y)/c;T=0,h
 V=y-d*F[0],d*F[1]
 L=(s*s*y-c*c*x,-q*(x+y));D0=c*y+s*h;M=(-c*D0,s*D0);Q=(-y,-k*length)
 a=ca,rt(1-ca*ca)
 U0=(1-u*u)/(1+u*u),2*u/(1+u*u)
 tv=s*U0[1]/(1-s*U0[0])
 U1=(1-tv*tv)/(1+tv*tv),2*tv/(1+tv*tv)
 b=mul(a,U1);C=mul(b,U0);D=mul(a,neg(U0))
 H=mul((-s,c),neg(b));A=mul((-s,c),neg(a))
 if mode==-1:H=A=(v[1],rt(1-v[1]*v[1]))
 m=v[5] if mode>=4 else u
 K=add(M,N(b),scale(m,e(b)))
 U=add(T,scale(m/s,e(H)),scale(-1/s,N(H)))
 f=[dot(sub(K,T),N(D)),dot(sub(U,L),N(A))+1/s-1]
 if mode<=0:
    R=ang(c*c*h-q*y,-length-c*D0,-k*c/(1+c),1);G=ang(c*length,s*length,1,1)
 elif mode<3:
    R=ang(x-M[0],-M[1],1,1);G=R
 def integrals(a,b,t):
    p,r=mul(a,t);u,v=mul(b,t)
    return (p-u,v-r)
 Y=sub((x,0),scale(d0,e(G)))
 if mode>=5:
    f[1]=dot(sub(V,U),N(A))-1/s
    f+=[A[0]-B[0]]
 if mode==6:
    base=(-y,0)
    start=ang(-base[0],h-base[1],1,-1)
    f[0]=dot(sub(K,base),N(D))-1
    I1,I2=integrals(start,D,neg(t))
 else:I1=I2=0
 l1,l2=integrals(A,B,t)
 m1,m2=add(scale(1/s,integrals(a,b,neg(t))),integrals(C,R,neg(t)))
 if mode<=0:t1,t2=integrals(R,G,t);n1=R[0]-G[0];n2=G[1]-R[1]
 else:t1=t2=n1=n2=0
 p=((G[0] if mode<=0 else R[0])-c*J-c*l1-k*n2)/q
 if mode>=3:
    p=2*v0/s
    if mode>=4:f+=[dot(sub(Y,K),N(C)),R[0]-C[0],G[0]-c*J-c*l1]
    else:f+=[dot(sub(Y,M),N(R))-1,G[0]-c*J-c*l1]
 j=(F[0]-s*l2-c*(m1+I1)-t1/c-s*I2)/s
 Z=F[1]-s*l1-c*(m2+I2)-t2/c+s*I1
 f+=[p+s*J+c*j-Z-G[1]-(s*s*p if mode<3 else 0)+c*l2+k*n1]
 return locals() if info else f
def guessD(k,mode):
 v0=[.0837,.47,.7526] if mode==-1 else [.05,(k-.233),.75]+([.2,.03] if mode==3 else [.214,.05,.08] if mode>=4 else [])
 if mode>=5:v0+=[.031]
 sol=find(lambda v:runD(k,v,mode),v0,tol=1.e-11)
 assert max(abs(sol.fun))<1e-7
 return sol.x
if __name__=='__main__':
 for k in [.23321,.234,.24,.245,.25,.26,.28,.29,.30,.31,.32,.33,.34,.34336]:
    for mode in [0,1,2]:
        try:
            z=runD(k,guessD(k,mode),mode,True)
            print(k,mode,np.round([z[i] for i in ['z','u','p','j','Z']],5),np.round([np.degrees(np.arccos(z[i][0])) for i in 'D a b C R H A B'.split()],3))
        except Exception as exc:print(exc)

