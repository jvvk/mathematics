from over import *
from itertools import product
def mulrow(r,x):return sum(a*b for a,b in zip(r,x))
def mag(x):return max(-x.l,x.h)
def calc(k,sig,mode,detail=False,factor=1,run=run,guess=guess):
 k0=I((k.l+k.h)//2);t=k0.l/S
 y=guess(t,sig,mode)
 def F(k,y):return run(k,y,sig,mode)
 def col(k,y,i):return [a.d for a in F(Jet(k,int(i==-1)),[Jet(x,int(j==i)) for j,x in enumerate(y)])]
 N=len(y)
 adj=np.linalg.inv(np.array([col(t,y,i) for i in range(N)]).T)
 v=[I(int(round(z*S))) for z in y]
 B=[[I(int(round(z*S))) for z in r] for r in adj]
 f0=F(k0,v);x=[-mulrow(r,f0) for r in B]
 g=col(k,v,-1)
 d=[u-mulrow(r,g)*(k-k0) for u,r in zip(x,B)]
 radius=[2*max(mag(u),max(map(mag,d))//(3 if mode==2 or 12<=mode<=18 else 300))+100000000 for u in d]
 radius=[factor*r for r in radius]
 box=[z+I(-r,r) for z,r in zip(v,radius)]
 cols=[col(k,box,j) for j in range(N)]
 M=[[int(i==j)-mulrow(r,C) for j,C in enumerate(cols)] for i,r in enumerate(B)]
 err=[(sum(mag(x)*y for x,y in zip(row,radius))+S-1)//S for row in M]
 assert all(2*e<r for e,r in zip(err,radius)),max(2*e/r for e,r in zip(err,radius))
 res=[a+b+I(-e,e) for a,b,e in zip(v,d,err)]
 if not detail:return res
 rhs=[-mulrow(r,col(k,box,-1)) for r in B]
 t=2*max(mag(x)/r for x,r in zip(rhs,radius))
 size=2*max((mag(x)*S+r-1)//r for x,r in zip(rhs,radius))
 dx=[I(-size*r//S,size*r//S+1) for r in radius]
 for _ in range(10):dx=[u+mulrow(row,dx) for u,row in zip(rhs,M)]
 return res,box,dx
if __name__=='__main__':
 import time
 for sig,t,m in [(1,19.43,1),(1,19.6,1),(1,19.86,0),(1,19.92,2),(-1,20.42,2),(-1,20.5,0),(-1,20.79,1)]:
    k=int(S*np.tan(np.radians(t)));ts=time.time()
    for j in [10,1,.1,.01]:
        try:
            x=calc(I(k,k+int(j*10**9)),sig,m)
            print(t,j,(time.time()-ts),x[0]);break
        except AssertionError as exc:print(t,j,exc)

def test(k,sig,mode,skip=-1):
 v=calc(k,sig,mode)
 Z=run(k,v,sig,mode,True)
 z,cg,p,J,n,m,l,o=v[:8]
 s,c,q,t,E,g,M,A0,B0,C0,D0,L,T,F,K,x,X,H,h= [Z[i] for i in 's c q t E g M A0 B0 C0 D0 L T F K x X H h'.split()]
 if mode==3:assert (skip==1 or z>0) and o>z and n>0 and v[9]>0 and sig*C0[1]<sig*D0[1]
 else:assert (mode==1 and skip==0 or z>0 and m>0 and o>0) and l>0 and n>0
 assert 0<cg<s and g[1]>c and p>0 and J>0 and x>X>0 and H>0 and h>0
 if mode==1:assert v[8]>0 and v[9]>0
 if mode==2:
    assert (skip==0 or v[8]<z) and (skip==2 or 0<v[8]) and z<v[9]<v[10] and v[11]>0
 elif mode!=3 and (mode!=0 or skip!=1):assert s*l>z
 if mode==3:pass
 elif mode==1:assert skip==1 or sig*C0[1]<sig*D0[1]
 else:
    ct,st=mul(C0,neg(B0))
    assert skip==0 and mode==0 or s*m*(1+ct)>sig*st
 assert sig*D0[1]<conv(9)/100
 if mode!=3 and not(mode==1 and skip==0):assert 0<sig*A0[1]<sig*B0[1]<sig*C0[1] and sig*D0[1]<conv(9)/100
 low=mul(M,(D0[0],-sig*D0[1]));high=mul(M,(D0[0],sig*D0[1]))
 assert low[1]>s and high[0]>s
 if mode in (0,1):assert 1+2*z*s*l<1/s
 assert high[0]>0 and low[1]>0 and D0[0]>0 and B0[0]>0 and C0[0]>0
 assert high[1]>0 and low[0]>0
 # mass
 span=gap(*A0,*B0)*sig/s+gap(*C0,*D0)*sig
 if mode==2:span+=gap(*Z['l0'],*A0)*sig
 assert span>0 and 2*(p+J+span)<conv(218)/100
 assert s+conv(1)/5<1
 # full vector: first tangent + t + any preliminary slack
 first=(Z['C'] if mode==3 else Z['b']) if sig==1 else Z['D']
 ext=s*sig*gap(*C0,*D0) if sig==1 else 0
 assert first[0]+q*p+ext<1
 # no down
 hor=first[0]+ext
 pos=(1+s)*span+s*s*p+s*J
 negv=c*span
 assert hor*hor+pos*pos<1 and hor*hor+negv*negv<1
 if mode in (1,3):
    cd,sd=Z['d'];C,D=Z['D'];R=Z['R']
    assert L[0]*sd+L[1]*cd+s*(R[0]*D+R[1]*C)+c*x*(sd*c-cd*s)>1
 # orientation event bounds
 pts=[(0,h),(X,H),(-X,H),(x,0),(-x,0),K,(-K[0],K[1])]
 if mode==3:
    P=add(L,scale(sig*o,e(Z["C"])))
    pts.extend([P,(-P[0],P[1])])
 def scores(U,V):
    return [[(i*U1+j*V1).l for i,j in pts] for U1,V1 in [(q*U+s*s*V,s*s*U-q*V),(-q*U+c*c*V,c*c*U+q*V),(-V,-U)]]
 def tri(a):return [scale(-1,a),mul(t,a),mul((s,-c),a)]
 for U,V in [(-c,-s)]+tri(g)+tri(neg(g)):
    assert sum(max(row) for row in scores(U,V))>S,('g',k,U,V)
 for side,idx in [(1,1),(1,2),(-1,0),(-1,1)]:
    rows=[scores(*tri((u,side*w))[idx]) for u,w in [low,high]]
    assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),('arc',k,side,idx)
 return 2*q*(p+J+span)
