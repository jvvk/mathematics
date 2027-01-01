from check import *
from scipy.optimize import root as solve
from math import *
def band(k,v,m=None,out=False):
 ca,cb=v;sa=rt(1-ca*ca);sb=rt(1-cb*cb)
 r=1/k;c=1/rt(1+k*k);s=k*c;q=c*s
 J=2*(cb*c-sb*s);cg=c*J;sg=rt(1-cg*cg)
 cd=2*c*sg*s-(c*c-s*s)*cg;sd=2*q*cg+(c*c-s*s)*sg
 cf=2*q*sb-(c*c-s*s)*cb;sf=2*q*cb+(c*c-s*s)*sb
 p=2*(cd*c-sd*s)/s
 w=r*(sb-sa);z=(cf-w)/s
 Z=p+c*z+s*J-sg

 # cos(w-b)-cos(w-a) = c(sb-sa)-s(cb-ca)
 cc=cd+r*(sb-sa)+ca-cb

 # sin(w-a)-sin(w-b) = c(ca-cb)+s(sa-sb)
 sc=sd-r*(ca-cb)+sb-sa
 eq=[cc*cc+sc*sc-1,sf-Z-r*(ca-cb)]
 return locals() if out else eq
def geom(a,z,ret=False):
 h,y,x,m,n,l,d=z
 s,c,r,q,cc,sc,cd,sd,cg,sg,cf,sf,ca,sa,cb,sb=[a[j] for j in 's c r q cc sc cd sd cg sg cf sf ca sa cb sb'.split()]
 X=m*cc;H=h-m*sc;U=X+n*cd;V=H-n*sd
 L=y-d*cf;B=d*sf
 A=-X-r*H;F=H-r*(y+X)
 eq=[U+l*cg-x,V-l*sg,q*U+s*s*V+c*c*h-1,s*y+c*h-1,c*x+c*L+s*B-1,
     -A*sa+(h-F)*ca-1/s,(L-A)*sb+(B-F)*cb-1/s]
 return locals() if ret else eq
def run(t):
 k=tan(radians(t));a=solve(lambda v:band(k,v),[.51,.38],tol=1e-11)
 z=band(k,a.x,None,True)
 w=solve(lambda v:geom(z,v),[.92,.5,.5,.4,.4,.1,.1],tol=1e-10)
 u=geom(z,w.x,True)
 ca,cb,cc,cd,cg,cf=[z[i] for i in ['ca','cb','cc','cd','cg','cf']]
 angles=np.arccos([ca,cb,cc,cd,cg,cf])
 X,H,U,V,L,B,A,F,h,y,x=[u[i] for i in 'X H U V L B A F h y x'.split()]
 p,J,Z,s,q,c=[z[i] for i in 'p J Z s q c'.split()]
 arc=A+1j*F+1j*np.exp(-1j*np.linspace(angles[0],angles[1],200))/s
 T=np.r_[1j*h,X+1j*H,U+1j*V,x,-y,-L+1j*B,-arc.conj()]
 us=np.arange(0,360,.1);vals=np.zeros(len(us))
 for v in [q+1j*s*s,-q+1j*c*c,-1j]:vals+=(np.exp(1j*np.radians(us)[:,None])*v.conjugate()*T).real.max(axis=1)
 print(t,a.success,w.success,np.round(np.r_[q*(p+J+z['z']+(angles[1]-angles[0])/s),np.degrees(angles),w.x,hypot(ca+q*p,c*c*p-z['sa']),vals.min(),us[vals.argmin()]],6))
if __name__=='__main__':
 for j in [17,18,18.5,18.8,19,19.5,20,21,22,23,24]:run(j)
