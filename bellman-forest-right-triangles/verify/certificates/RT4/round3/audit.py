# independent path-length checks at representative roots, in natural units
from reflect import *
from math import hypot,atan,acos
import slope,edge,cap3
def angle(c):return acos(c)
def v(a):return (a.l+a.h)/(2*S) if isinstance(a,I) else float(a)
def compare(m,k,L,W):
 print('%6s %.9f  %.11f  %.11f'%(m,k,L,W))
 assert abs(W-L)<1.e-8
def thin(k,m):
 x=v(bracket(I(round(S*k)),m))
 z=xyz(k,x,m,True)
 c,s,y,h,p,Q,q=[z[j] for j in 'c s y h P Q q'.split()]
 d,a,b,H,A,B=[angle(z['c'+j]) for j in 'dabHAB']
 def side(o,C,r,D,R,d,a,b):
    T=h*1j;C=complex(*C);D=complex(*D)
    return abs(C+r*1j*np.exp(-1j*d)-T)+r*(a-d)+abs(D-C+(R-r)*1j*np.exp(-1j*a))+R*(b-a)+abs(o-D-R*1j*np.exp(-1j*b))
 if m=='S':
    L=2*side(x,z['M'],1,z['L'],1,d,a,b)
    W=2*(p+b-d)
 else:
    W=p+Q+(A-H+b-a)/c+a-d+B-A
    L=side(x,z['M'],1,z['N'],1/c,d,a,b)+side(y,z['U'] if m=='D0' else z['L'],1/c if m=='D0' else 1,z['L'],1,H,A,B)
 compare(m,k,q*L,q*W)
def mid(k,m):
 z=fun(k,guess(k,m),m,True)
 h,p,J,n,q,c=[z[j] for j in 'h p J n q c'.split()]
 d,a,b=[angle(z['c'+j]) for j in 'dab']
 if m==5:
    j=angle(z['ce'])
    M=z['mx']+1j*z['my']
    W=p+J+j-d+(b-a)/c
    length=abs(M+1j*np.exp(-1j*d)-1j*h)+j-d+abs(z['X']+1j*z['H']-M-1j*np.exp(-1j*j))+z['l']+n+(b-a)/c
 elif m<6:
    M=z['mx']+1j*z['my'];L=z['lx']+1j*z['ly'] if m<=2 else M
    W=p+J+b-d
    length=abs(M+1j*np.exp(-1j*d)-1j*h)+(b-d)+abs(M-L)+abs(z['X']+1j*z['H']-L-1j*np.exp(-1j*b))+n
 else:
    W=p+J+(b-a)/c
    length=z['z']+z['r']+z['l']+(b-a)/c+n
 compare(m,k,2*q*length,2*q*W)
if __name__=='__main__':
 for k in [.001,.05,.056,.1,.2,.232]:
    thin(k,'D0' if k<.055 else 'D1')
    thin(k,'S')
 for m,k in enumerate([.27825,.28,.30,.35,.39,.405,.43,.4681]):
    if k:mid(k,m)
 for k in [.512,.516,.5203]:
    old=k>.52026166
    z=slope.sys(k,[v(a) for a in slope.enclose(I(round(k*S)),old)[0]],old,True)
    a,b=map(angle,[z['A'],z['B']])
    compare('slope',k,z['H']/z['g']+z['d']+z['m']+z['n']+z['y']+z['s']*(b-a),z['p']+z['c']*z['G']+z['s']*(b-a))
 for k in [.468216,.46822]:
    c=1/rt(1+k*k);s=k*c;r=1/k;R=k+r;C=c*c-s*s;F=2*s*c
    d,h,ca,sa,cb,sb=[v(i.x) for i in edge.form(Jet(I(round(k*S)),1))]
    x=(1-R*h-d*(C-k*F))/2;w=c-r*h-2*x
    X=x+d*C;H=h-d*F;D=X+x+w
    m=-(2*X+k*H)*ca+k*D*sa;n=(D+k*H)*cb-(k*D-H)*sb
    span=angle(cb)-angle(ca)
    compare('edge',k,2*(x+d+m+n+s*span),2*(.5-ca+c*(cb-k*(sb-sa))+s*span))
 for k in [.627,.64,.66,.66156]:
    h=v(cap3.solve(I(round(k*S))))
    c=1/rt(1+k*k);s=k*c
    _,x,w,D,m,n,ca,sa,cb,sb,p,A=cap3.fun(k,h)
    span=angle(cb)-angle(ca)
    compare('cap',k,2*(x+m+n+s*span),2*(p+c*A+s*span))

 from verifyband import fit
 for k in [.3434,.345,.3469]:
    z,u=fit(I(round(k*S)))
    ca,sa,cb,sb,q,p,Z,J,s=[v(z[j]) for j in 'ca sa cb sb q p z J s'.split()]
    A,F,h,L,B,d,m,n,l=[v(u[j]) for j in 'A F h L B d m n l'.split()]
    arc=(angle(cb)-angle(ca))/s
    compare('band',k,q*(A*ca+(h-F)*sa+arc+(L-A)*cb-(B-F)*sb+d+m+n+l),q*(p+Z+J+arc))
