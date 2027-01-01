from check import *
from scipy.optimize import root as solve
from math import *
def forces(k,v,after,out=False):
 ca,cb=v;sa=rt(1-ca*ca);sb=rt(1-cb*cb)
 r=1/k;c=1/rt(1+k*k);s=k*c;q=c*s
 h=r*(sb-sa)+ca-cb;j=r*(ca-cb)+sa-sb
 cd,sd=(ca,sa) if after else (ca+h,sa-j)
 ce,se=(cb-h,sb+j) if after else (cb,sb)
 p=sd/(c*c);J=2*(ce*c-se*s)-s*p
 cg=2*q*se-(c*c-s*s)*ce;sg=2*q*ce+(c*c-s*s)*se
 eq=[(cd*cd+sd*sd+ce*ce+se*se-2)/(ca-cb),c*J+r*(sb-sa)-cg]
 return locals() if out else eq
def path(z,v,after,out=False):
 x,H,m,n=v
 ca,sa,cb,sb,cd,sd,ce,se,cg,sg,c,s,q,r=[z[i] for i in 'ca sa cb sb cd sd ce se cg sg c s q r'.split()]
 X=x-n*cg;Y=n*sg
 if after:U=X-m*ce;V=Y+m*se
 else:U=m*cd;V=H-m*sd
 A=-U-r*V;B=V-r*(x+U)
 L,K,R,Z=(0,H,U,V) if after else (U,V,X,Y)
 eq=[c*(X+x)+s*Y-1,q*X+s*s*Y+c*c*H-1,(L-A)*sa+(K-B)*ca-1/s,(R-A)*sb+(Z-B)*cb-1/s]
 return locals() if out else eq
def run(t,after):
 k=tan(radians(t))
 u=.576 if after else .55
 sol=solve(lambda v:forces(k,v,after),[u+.008,u-.008],tol=1.e-11)
 z=forces(k,sol.x,after,True)
 w=solve(lambda v:path(z,v,after),[.51,.93,.43,.22])
 a=path(z,w.x,after,True)
 globals().update(a)
 u,v=acos(ca),acos(cb)
 arc=A+1j*B+1j*np.exp(-1j*np.linspace(u,v,101))/s
 pts=np.r_[1j*H,X+1j*Y,U+1j*V,x,arc]
 pts=np.r_[pts,-pts.conj()]
 us=np.arange(0,360,.05);vals=np.zeros(len(us))
 for w1 in [q+1j*s*s,-q+1j*c*c,-1j]:vals+=(np.exp(1j*np.radians(us)[:,None])*w1.conjugate()*pts).real.max(axis=1)
 print(t,after,np.round([2*q*(z['p']+z['J']+(v-u)/s),*np.degrees([acos(cd),u,v,acos(ce),acos(cg)]),m,n,-(L-A)*ca+(K-B)*sa,(R-A)*cb-(Z-B)*sb,vals.min(),us[vals.argmin()]],6))
if __name__=='__main__':
 for j in [19.4,19.6,19.7,19.8,19.9,20,20.3,20.4,20.5,20.6,20.7]:run(j,j<20)
