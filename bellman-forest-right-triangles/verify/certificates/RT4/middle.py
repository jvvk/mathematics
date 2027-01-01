from multi import *
def divsin(k,x):
 s=k/rt(1+k*k)
 return (1-s)*x[1]/((1+s)*(1+x[0]))
def two(s,x):
 a,b=t2(x)
 return t2(s*b/(1-s*a))
def runN(k,v,mode,info=False):
 z,m,d0,length=v[:4]
 r=1/k;c=1/rt(1+k*k);s=k*c;q=s*c;t=c,s;W=-s,c;e0=s,c
 if mode==7:z2=z;J=2*z
 else:z2,J=v[5:7]
 w=rt(1-z*z);w2=rt(1-z2*z2);F=mul(e0,(w2,z2));A=mul(e0,(w,-z))
 B=mul(t,t);a=mul(B,(w,z));aa=mul(B,(w2,-z2))
 G=c*J,rt(1-c*c*J*J);C=mul(mul(e0,e0),neg(G))
 v0=mul(G,neg(e0))[1]
 u1=divsin(k,mul(C,neg(a)));X1=mul(a,neg(t2(u1)))
 b=mul(C,neg(t2(u1)));H=mul(W,neg(b))
 u=mul(X1,neg(aa));u=u[1]/(1+u[0]) if mode==7 else v[4]
 X=mul(aa,t2(u));P=mul(aa,neg(two(s,u)))
 D=mul(P,neg(t2(u)));I=mul(W,neg(P))
 x=(length+k/(1+c)-d0*v0/c)/2;y=length-x;h=(1-s*y)/c;T=0,h
 if mode>=10:
    rho=v[7];p=2*v0/s;top=A[0]+q*p,c*c*p-A[1]
    dx,dy=scale(rho,e(top))
    x+=(dx+dy/k)/2;y=length-x;h=(1-s*(y+dx))/c-dy;T=0,h
    Tr=dx,h+dy
 D0=c*y+s*h;M=(-c*D0,s*D0)
 K=add(M,N(b),scale(m,e(b)))
 U=add(T,scale(m/s,e(H)),scale(-1/s,N(H)))
 base=(-y,0)
 if mode<10:start=ang(y,h,1,-1)
 if mode==10:start=ang(y+dx,h+dy,1,-1)
 K0=add(base,N(D),scale(u,e(D)))
 U2=add((y,0),scale(-u/s,e(I)),scale(-1/s,N(I)))
 if mode>=11:
    v2=v[8]
    start=D;K0=add(base,N(P),scale(-v2,e(P)))
    U2=add((y,0),scale(-v2/s,e(I)),scale(-1/s,N(I)))
 l=(1-c*x-dot(U,N(e0))-w/s)/z
 if mode in (7,8):l=v[-1]
 V=add(U,scale(1/s,N(A)),scale(l,e(A)))
 l2=dot(sub(U2,V),e(F))
 Y=sub((x,0),scale(d0,e(G)))
 p=2*v0/s
 def integ(U,V):
    x,y=mul(U,neg(t));u,v=mul(V,neg(t))
    return x-u,v-y
 I1,I2=integ(start,D)
 m1,m2=scale(1/s,add(integ(P,aa),integ(a,b)))
 if mode>=9:
    H=A;b=a;X1=C;u1=k*0
    V=add(T,scale(m/s,e(A)))
    K=add(scale(-s,(s*V[0]+c*V[1],c*V[0]-s*V[1])),(-c*c*y,q*y),N(C))
    l2=dot(sub(U2,V),e(F))
    m1,m2=scale(1/s,integ(P,aa))
 if mode>=8:m1,m2=add((m1,m2),integ(X,X1))
 j=(I[0]-c*(m1+I1)-s*I2)/s
 Z=I[1]-c*(m2+I2)+s*I1
 f=[p+s*J+c*j-Z-G[1],dot(sub(Y,K),N(C)),dot(sub(V,U2),N(F))-1/s,dot(sub(K,K0),N(X))]
 if mode>=8:
    f[-1]=s*l-u1 if mode==8 else c*x+dot(V,N(e0))-1
    f+=[s*l2-u]
    f+=list(sub(sub(e(A),e(F)),add(scale(s,sub(e(mul(W,neg(X1))),e(mul(W,neg(X))))),scale(J,N(e0)))))
 if mode in (7,8):f+=[c*x+dot(V,N(e0))-1]
 if mode>=10:f+=[dot(top,top)-1]
 if mode>=11:f+=[dot(sub(K0,Tr),N(D))]
 return locals() if info else f
def guessN(k,mode):
 v0=[.065,.13,.135,1/c0(k)-.01]
 if mode==8:v0=[.07,.14,.15,1.055,.018,.065,.132]
 if mode==9:v0=[.124,.33,.29,1.062,.014,.107,.152]
 if mode>=10:v0=[.117,.33,.29,1.064,.014,.109,.154,.01]
 if mode==10:v0=[.105,.309,.314,1.059,.021,.111,.168,.058]
 if mode>=11:v0=[.1,.29,.32,1.05,.025,.11,.18,.09,.03]
 if mode in (7,8):v0+=[.15]
 sol=find(lambda v:runN(k,v,mode),v0,tol=1e-11)
 assert max(abs(sol.fun))<1e-9
 return sol.x
def c0(k):return 1/(1+k*k)**.5
if __name__=='__main__':
 for k in [.356,.357,.358,.36,.362,.364,.366,.368,.37,.38,.39,.4,.41,.42,.43,.44,.45]:
    try:
        v=guessN(k,8);h=runN(k,v,8,True)
        print(k,np.round([*v,h['l'],h['l2']],5),np.round([np.degrees(np.arccos(h[i][0])) for i in 'start D P aa X X1 a b C'.split()],3))
    except Exception as exc:print(k,exc)

