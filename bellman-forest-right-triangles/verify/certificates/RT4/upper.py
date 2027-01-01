from direct import *
from verifyover import calc,product
from slope import sys as sys3,weights,other
def fun(k,v,i,info=False):
 l,A,n,d,y,m=v[:6]
 r=1/k;R=k+r;c=1/rt(1+k*k);s=k*c;q=s*c
 f=v[6] if i>=1 else 0
 J=v[7] if i>=2 else 0
 L=rt(1-l*l);a=rt(1-A*A)
 B,b=ang(1,-r,a-r*c*J,1)
 p=2*s*(s*L+c*l)
 if i==4:p=2*c*(s*a-c*A)
 G=k*(a-k*p-l);g=rt(1-G*G)
 delta=mul(mul((c,s),(c,s)),(L,l))
 C,S2=delta
 tau=mul(mul((s,c),(s,c)),(A,-a))
 D=c*c*(s*b+n*B-k*(n*b-s*B))
 H=c*c*(k*(s*b+n*B)+n*b-s*B)
 zeta=mul(mul((s,c),(s,c)),neg(delta))
 if i==4:zeta=d,rt(1-d*d);d=0
 w=v[8] if i>=3 else 0
 x=H*G/g;X=x+d*C+w*zeta[0];h=H+d*S2+w*zeta[1];T=X+y*L;U=h-y*l
 Y=k*(A-B)-(b-a)
 residual=[l-r*p-Y-s*J+g,L-G-p-A,T+r*U-c,y*L+r*h+k*U+f*(tau[0]-k*tau[1])-1,
       -k*H+s*a-m*A-d*C-w*zeta[0]-y*L-f*tau[0],-k*D+s*A+m*a-d*S2-w*zeta[1]+y*l+f*tau[1]]
 if i==4:residual+=[L-p-J*c-zeta[0],l-r*p-J*s+zeta[1]]
 elif i>=1:residual+=[p-2*c*(s*a-c*A)]
 if i>=2:residual+=[D/s+H/c-1+w*(s*zeta[1]-c*zeta[0])/q]
 if i==3:residual+=[J-2*(c*C-s*S2)]
 return locals() if info else residual
def guessU(k,i):
 v0=[.15,.17,.11,.06,.29,.07,.01,.04][:6+i]
 if i==3:v0=[.149,.169,.004,.10,.20,.15,.09,.006,.05]
 if i==4:v0=[.149,.169,.005,.45,.20,.15,.09,.006,.15]
 z=find(lambda v:fun(k,v,i),v0,tol=1e-11)
 assert max(abs(z.fun))<1e-8
 return z.x
def encU(k,i,*args):
 return calc(k,0,i,*args,run=lambda k,v,s,i:fun(k,v,i),guess=lambda k,s,i:guessU(k,i))
if __name__=='__main__':
 for i in [0,2]:
    for k in ([.511335,.51134] if i==0 else [.51130,.51132]):
        v=guessU(k,i);z=fun(k,v,i,True)
        print(i,k,np.round(v,5),round(z['D']/z['s']+z['H']/z['c']-1,6),round(z['C']-z['s'],6))

