from direct import *
def t2(u):return (1-u*u)/(1+u*u),2*u/(1+u*u)
def runM(k,v,mode,info=False):
 z,u,m,v0,alpha,cb,d0=v[:7]
 r=1/k;c=1/rt(1+k*k);s=k*c;q=s*c;t=c,s;W=-s,c;e0=s,c
 w=rt(1-z*z);J=2*z;F=mul(e0,(w,z));A=mul(e0,(w,-z))
 B=mul(t,t);a=mul(B,(w,z));aa=mul(B,(w,-z))
 b=cb,rt(1-cb*cb);H=mul(W,neg(b))
 P=alpha,rt(1-alpha*alpha);D=mul(P,neg(t2(u)));I=mul(W,neg(P))
 rc,rs=mul(I,neg(e0))
 length=(1-(1/w-rc+u*rs)/s)/c
 rw=rt(1-v0*v0);C=mul(e0,(rw,-v0));G=mul(e0,(rw,v0))
 x=(length+k/(1+c)-d0*v0/c)/2;y=length-x;h=(1-s*y)/c;T=0,h
 D0=c*y+s*h;M=(-c*D0,s*D0)
 K=add(M,N(b),scale(m,e(b)))
 U=add(T,scale(m/s,e(H)),scale(-1/s,N(H)))
 V=add(U,scale(1/s,N(A)),scale(z/(s*w),e(A)))
 base=(-y,0);start=ang(y,h,1,-1)
 Y=sub((x,0),scale(d0,e(G)))
 p=2*v0/s
 def integ(U,V):
    x,y=mul(U,neg(t));u,v=mul(V,neg(t))
    return x-u,v-y
 I1,I2=integ(start,D)
 m1,m2=scale(1/s,add(integ(P,aa),integ(a,b)))
 j=(I[0]-c*(m1+I1)-s*I2)/s
 Z=I[1]-c*(m2+I2)+s*I1
 f=[p+s*J+c*j-Z-G[1],G[0]-c*J,dot(sub(Y,K),N(C))]
 f+=list(sub(K,add(base,N(D),scale(u,e(D)))))
 f+=list(sub(scale(s,sub(e(D),e(C))),add(sub(e(P),e(aa)),sub(e(a),e(b)))))
 return locals() if info else f
def guessM(k,mode):
 v0=[.064,.031,.12,.221,.812,.638,.11]
 sol=find(lambda v:runM(k,v,mode),v0,tol=1e-11)
 assert max(abs(sol.fun))<1e-8
 return sol.x
if __name__=='__main__':
 for k in [.356,.357,.36,.362,.364,.366,.368,.37,.38,.39,.4,.41,.42,.43,.44,.45]:
    try:
        v=guessM(k,7);h=runM(k,v,7,True)
        print(k,np.round(v,4),np.round([np.degrees(np.arccos(h[i][0])) for i in 'start D P aa a b C'.split()],3))
    except Exception as exc:print(k,exc)

