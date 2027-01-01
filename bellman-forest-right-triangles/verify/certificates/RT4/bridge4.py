from middle import *
def runB(k,v,mode,info=False):
 z,m,d0,ci,u,rho=v[:6]
 c=1/rt(1+k*k);s=k*c;q=s*c;t=c,s;e0=s,c
 J=2*z;w=rt(1-z*z);A=mul(e0,(w,-z));F=mul(e0,(w,z))
 I=ci,rt(1-ci*ci)
 delta=t2(u);d=mul(I,neg(delta));b=mul(d,neg(two(c,u)));B=mul(b,neg(delta))
 G=scale(-1,neg(mul(t,d)));H=scale(-1,neg(mul(t,b)))
 C=mul(mul(e0,e0),neg(G));v0=mul(G,neg(e0))[1];p=2*v0/s
 top=A[0]+q*p,c*c*p-A[1];dx,dy=scale(rho,e(top))
 start=add(N(B),scale(u,e(B)))
 length=dot(start,N(I))/I[1]
 shift=add(scale(-u/c,e(H)),scale(1/c,sub(N(G),N(H))),scale(-d0,e(G)))
 x=(length+k/(1+c)-dot(shift,N(e0))/c+dx+dy/k)/2;y=length-x
 h=(1-s*(y+dx))/c-dy;T=0,h;Tr=dx,h+dy
 V=add(T,scale(m/s,e(A)));Y=add((x,0),shift)
 j=ci/s;Z=I[1]
 nx,ny=add(sub(e(F),e(B)),scale(1/c,sub(e(b),e(d))))
 f=[G[0]-c*J-nx,G[1]-ny-p-s*J-c*j+Z,dot(top,top)-1,dot(sub(Y,Tr),N(C))]
 f+=list(sub(add(V,(x,0)),sub(N(F),scale(z/(1+w),e(F)))))
 return locals() if info else f
def guessB(k,i):
 v0=[.0135,.191,.498,.294,0,.342]
 sol=find(lambda v:runB(k,v,i),v0,tol=1e-11)
 assert max(abs(sol.fun))<1.e-8
 return sol.x
if __name__=='__main__':
 for k in [.51002421,.51003,.51005,.5101,.5102,.5103,.5104,.5105,.5106,.5107,.5108,.5109,.511,.5111,.5112,.51128,.51129,.5113,.51134]:
    try:
        v=guessB(k,19);h=runB(k,v,19,True)
        print(k,np.round(v,6),np.round([np.degrees(np.arccos(h[j][0])) for j in 'F B b d I G H'.split()],4))
    except Exception as exc:print(k,exc)

