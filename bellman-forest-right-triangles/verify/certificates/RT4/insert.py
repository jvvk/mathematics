from middle import *
def runI(k,v,mode,info=False):
 z,m,d0,length,u,z2,J,rho,v2,cd,cp,cb,eps=v
 c=1/rt(1+k*k);s=k*c;q=s*c;t=c,s;W=-s,c;e0=s,c
 def co(x):return x,rt(1-x*x)
 def si(x):return rt(1-x*x),x
 B=co(cb);r1=mul(B,si(-eps));r2=mul(B,si(eps))
 w=rt(1-z*z);F=mul(e0,si(z2));A=mul(e0,si(-z))
 a=mul(W,neg(A));aa=mul(W,neg(F))
 L=mul(W,neg(r2));R=mul(W,neg(r1))
 P=co(cp);D=co(cd)
 dfirst=mul(P,neg(D));Zr=mul(L,dfirst);Z2=mul(R,neg(t2(u)))
 if mode>=15:Zr=D
 nx,ny=scale(2*eps,N(B))
 if mode>=14:nx,ny=sub((nx,ny),scale(s,sub(e(mul(W,neg(Z2))),e(mul(W,neg(Zr))))))
 G=co(c*J+nx);C=mul(mul(e0,e0),neg(G))
 v0=mul(G,neg(e0))[1]
 X=mul(aa,t2(u));P=co(cp);D=co(cd);I=mul(W,neg(P))
 p=2*v0/s;top=A[0]+q*p,c*c*p-A[1]
 dx,dy=scale(rho,e(top))
 x=(length+k/(1+c)-d0*v0/c+dx+dy/k)/2;y=length-x
 h=(1-s*(y+dx))/c-dy;T=0,h;Tr=dx,h+dy
 base=(-y,0)
 U2=add((y,0),scale(-v2/s,e(I)),scale(-1/s,N(I)))
 K0=add(base,N(P),scale(-v2,e(P)))
 Be=(s*s*x-c*c*y,q*length)
 if mode>=15:K0=add(Be,scale(1-s,N(D)))
 V=add(T,scale(m/s,e(A)))
 K=add(scale(-s,(s*V[0]+c*V[1],c*V[0]-s*V[1])),(-c*c*y,q*y),N(C))
 l2=dot(sub(U2,V),e(F))
 Y=sub((x,0),scale(d0,e(G)))
 def integ(U,V):
    x,y=mul(U,neg(t));u,v=mul(V,neg(t))
    return x-u,v-y
 g0=mul(W,neg(B))
 force=sub(sub(e(P),e(aa)),scale(2*eps,N(g0)))
 m1,m2=add(scale(1/s,sub(integ(P,aa),scale(2*eps,N(mul(g0,neg(t)))))),integ(X,C) if mode<16 else (0,0))
 if mode>=14:m1,m2=add((m1,m2),integ(Zr,Z2))
 j=(I[0]-c*m1)/s;Z=I[1]-c*m2
 f=[p+s*J+c*j-Z+ny-G[1],dot(sub(Y,K),N(C)),dot(sub(V,U2),N(F))-1/s,c*x+dot(V,N(e0))-1,s*l2-u]
 f+=list(sub(sub(e(A),e(F)),add(scale(s,sub(e(mul(W,neg(C))),e(mul(W,neg(X))))),scale(J,N(e0)))))
 f+=[dot(top,top)-1,dot(sub(K0,Tr),N(D))]
 f+=list(sub(force,scale(s,sub(e(D),e(X)))))
 f+=list(add(U2,(x,0),scale((1/s-1)/si(eps)[0],N(B))))
 L=mul(W,neg(r2));R=mul(W,neg(r1))
 dfirst=mul(P,neg(D));Zr=mul(L,dfirst)
 if mode>=13:
    U3=add(V,scale((v2 if mode>=16 else u)/s,e(F)),scale(-1/s,N(F)))
    K1=add(scale(-s,(s*U3[0]+c*U3[1],c*U3[0]-s*U3[1])),(-c*c*y,q*y))
    Z2=mul(R,neg(t2(u)))
    f=f[:2]+f[3:4]+f[5:9]
    f+=[dot(add(U2,(x,0)),N(r2))+1/s-1,dot(add(U3,(x,0)),N(r1))+1/s-1,dot(sub(K1,K0),N(Zr))]
    f+=[L[0]-mul(P,two(s,dfirst[1]/(1+dfirst[0])))[0],aa[0]-mul(R,two(s,u))[0],Zr[0]-Z2[0]]
    if mode>=14:
        f[9]=s*dot(add(U2,(x,0)),e(r2))-(1-s)*dfirst[1]/(1+dfirst[0])
        f[-1]=s*dot(add(U3,(x,0)),e(r1))+(1-s)*u
    if mode>=15:
        Zr=D
        f[7]=length*r2[1]-1
        f[9]=v2-s*length*r2[0]
        f[10]=L[0]-P[0]
    if mode>=16:
        f[9]=X[0]-C[0]
        f[3:5]=[z-z2,J-2*z]
        f[1]=dot(sub(Y,K1),N(C))
    if mode>=17:
        K1=add(Be,scale(1-s,N(C)))
        f[1]=dot(sub(Y,K1),N(C))
        f[8]=dot(add(V,(x,0)),N(F))-1
        f[9]=Z2[0]-C[0]
        f[11]=R[0]-aa[0]
        f[12]=v2+s*dot(add(V,(x,0)),e(F))
    if mode>=18:
        f[1]=dot(sub(Y,Tr),N(C))
        f[6]=D[0]-C[0]
 return locals() if info else f
def guessI(k,mode):
 w=runN(k,guessN(k,11),11,True)
 x,y=add(w['U2'],(w['x'],0))
 if mode>=13:return solve13(k,mode)
 sol=find(lambda v:runI(k,v,mode),list(w['v'])+[w['D'][0],w['P'][0],-y/np.hypot(x,y),0],tol=1e-11)
 assert max(abs(sol.fun))<1e-9
 return sol.x
def solve13(k,mode=13):
 v=guessI(.468592,12) if mode<16 else solve13(.48523,15)
 if mode==16:v[8]=v[4]
 sol=find(lambda v:runI(k,v,mode),v,tol=1e-11)
 assert max(abs(sol.fun))<1e-9
 return sol.x
if __name__=='__main__':
 for k in [.45641655,.456417,.45645,.4565,.4566,.4567,.4568,.457,.458,.459,.46,.461,.462,.463,.464,.465,.466,.467]:
    try:
        v=guessI(k,12);w=runI(k,v,12,True)
        print(k,np.round([v[4],v[8],v[-1]],6),np.round([np.degrees(np.arccos(w[i][0])) for i in 'D P X F r1 r2 I G'.split()],4))
    except Exception as err:print(k,err)

