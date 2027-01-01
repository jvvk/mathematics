from analytic import *
from extras import dist,tangent,point
for A in ['4.822']:
 a=D*R(A);r=root(a)
 t,x,y,s,k,l=data(a,r)
 f=formula(a,r)
 p=r-R('.079')*a
 q=t+R('.052')*a
 d=(x-p).sin()-s*(p-r).cos()
 xi=p+(s*(2*(x-r).sin()-s)+d*d).sqrt().asin()
 z=p+a
 v=2*z-xi
 b=90*D-a/2
 T=tangent(q+a,b)
 lo,hi=R(0),a
 for i in range(65):
  h=(lo+hi)/2
  value=T[0]*(q+h).cos()+T[1]*(q+h).sin()-2*h.cos()+1
  if value<0:lo=h
  else:hi=h
 w=q-h
 U=tangent(z,v)
 V=tangent(w,q)
 slope=(U[0]*xi.cos()+U[1]*xi.sin()-(xi-p).cos())/(xi-p).sin()
 B=(p.cos()-slope*p.sin(),p.sin()+slope*p.cos())
 g=2*k*T[0]-k*B[0]+l*B[1]+dist(B,U)+dist(U,point(v))+w-v+dist(point(w),V)+dist(V,T)
 assert p>a and q>p+2*a and q+2*a<b and z<v<w<q and B[0]>1
 length0=dist(B,U)+dist(U,point(v))+w-v+dist(point(w),V)+dist(V,T)
 assert length0+norm(*T)<R('2.26') and g-f<-R('0.00000008')
 print('obstruction',A,'g-f',g-f,'coefficient',length0+norm(*T))
