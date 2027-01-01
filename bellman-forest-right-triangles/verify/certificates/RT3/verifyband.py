from band import band,geom
from check import *
from itertools import product
from scipy.optimize import root as solve
def fit(k):
 def jac(k,v):
    return [[a.d for a in band(Jet(k),[Jet(u,int(i==j)) for j,u in enumerate(v)])] for i in range(2)]
 k0=I((k.l+k.h)//2)
 t=k0.l/S
 v=solve(lambda v:band(t,v),[.51,.38],tol=1.e-11).x
 def matrix(y):return [[I(round(float(a)*S)) for a in row] for row in np.linalg.inv(np.array(y).T)]
 def mul(r,w):return sum(a*b for a,b in zip(r,w))
 def contract(M,y,cols,d,rad):
    B=[[int(i==j)-mul(r,col) for j,col in enumerate(cols)] for i,r in enumerate(M)]
    assert all(2*sum(max(-a.l,a.h) for a in r)<S for r in B)
    return [a+b+sum(c*I(-rad,rad) for c in r) for a,b,r in zip(y,d,B)]
 M=matrix(jac(t,v));y=[I(round(float(a)*S)) for a in v]
 f=band(k0,y);g=[a.d for a in band(Jet(k,1),[Jet(z) for z in y])]
 d=[-mul(r,f)-mul(r,g)*(k-k0) for r in M]
 rad=2*max(max(abs(a.l),abs(a.h)) for a in d)+10000
 box=[a+I(-rad,rad) for a in y]
 angle=contract(M,y,jac(k,box),d,rad)
 a=band(k,angle,None,True)
 af=band(t,v,None,True)
 w=solve(lambda b:geom(af,b),[.92,.5,.5,.4,.4,.1,.1]).x
 def gj(a):
    return [[u-b for u,b in zip(geom(a,[int(i==j) for j in range(7)]),geom(a,[0]*7))] for i in range(7)]
 N=matrix(gj(af));z=[I(round(float(j)*S)) for j in w]
 f=geom(a,z)
 d=[-mul(r,f) for r in N]
 rad=2*max(max(abs(j.l),abs(j.h)) for j in d)+10000
 par=contract(N,z,gj(a),d,rad)
 return a,geom(a,par,True)
def test(k):
 z,u=fit(k)
 ca,sa,cb,sb,cc,sc,cd,sd,cf,sf,cg,sg,c,s,q,p,J,Z,r,w=[z[j] for j in 'ca sa cb sb cc sc cd sd cf sf cg sg c s q p J Z r w'.split()]
 X,H,U,V,L,B,A,F,h,y,x,m,n,l,d=[u[i] for i in 'X H U V L B A F h y x m n l d'.split()]
 assert min(j.l for j in [X,H,U,V,L,B,h,y,x,m,n,l,d,p,J,Z,z['z'],sa,sb,sc,sd,sf,sg])>0
 assert c>ca>cb>s>cf>0 and c>cc>cd>s>cg>0
 assert cc>c*sb-s*cb and c*sa-s*ca>cd
 assert -A*ca-(h-F)*sa<0 and (L-A)*cb-(B-F)*sb>0
 assert (ca+q*p)*(ca+q*p)+(c*c*p-sa)*(c*c*p-sa)<1
 assert cc*cc+(sg-sc)*(sg-sc)<1
 assert ca*ca+(sf-sa)*(sf-sa)<1 and ca*ca+(sf-Z)*(sf-Z)<1
 span=gap(ca,sa,cb,sb)
 assert s+span/2<1
 W=p+z['z']+J+span/s
 assert W<conv(218)/100
 pts=[(0,h),(X,H),(U,V),(x,0),(-y,0),(-L,B)]
 def scores(U,V):
    return [[(i*U1+j*V1).l for i,j in pts] for U1,V1 in [(q*U+s*s*V,s*s*U-q*V),(-q*U+c*c*V,c*c*U+q*V),(-V,-U)]]
 def tri(G,F):return [(-G,-F),(c*G-s*F,s*G+c*F),(s*G+c*F,s*F-c*G)]
 for i,(G,Y) in enumerate([(cc,sc),(cd,sd),(cg,sg),(cf,-sf)]):
    for j,(u,v) in enumerate(tri(G,Y)):
        assert sum(max(r) for r in scores(u,v))>S,(i,j,k)
 C=F+q*(x+y);D=A+c*c*x-s*s*y
 assert C<0 and D<0 and D*cb-C*sb<0 and 1/s+D*sb+C*cb>1
 for i in [1]:
    rows=[scores(*tri(G,-Y)[i]) for G,Y in [(ca,sa),(cb,sb)]]
    assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(6),repeat=3)),('arc',i,k)
 return q*W
if __name__=='__main__':
 for j in range(3434,3469):
    print(j,cover(test,j*S//10000,(j+1)*S//10000),flush=True)
