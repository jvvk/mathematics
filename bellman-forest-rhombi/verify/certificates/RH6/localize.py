# Certified localization using symmetric and asymmetric linear tests.
from flint import arb,ctx
import math
import numpy as np
ctx.prec=80
def cell(i):
 a=arb(2*i+1,1)/200000
 b=(arb.pi()-a)/2; S=b.sin(); C=b.cos()
 r=arb('0.290')+arb('.305')*a
 X=1/(2*r.cos());q=(X-C)/S;y=b-2*q.atan()
 assert y>r and y<b and r>a and y+2*a<b
 U=2*(r.tan()+y-r+q)
 assert U<arb("2.30")
 # floating proposals for a test x and two test y's, verified below.
 c=float(C.mid());s=float(S.mid());A=float(a.mid())
 ms=np.arange(1, min(25,int(.25/A)+1))
 xs=np.arange(.20,.418,.002)
 x=xs[None,:]
 spans=np.vstack([np.broadcast_to(2*A*ms[:,None],(len(ms),len(xs))),
                  np.arange(.52,.802,.004)[:,None]-x])
 Y=x+spans
 kval=np.maximum(0,np.floor(spans/(2*A+1.01e-5))-1)
 kval[:len(ms),:]=ms[:,None]-1
 W=(kval*A**3+(spans/2-kval*A)**3)/3
 K=spans+np.cos(Y)/s-W
 V=2*np.sin(x)-np.sin(Y)-c*np.cos(Y)/s
 def test(l1,h1,l2,h2,typ):
  weak=typ=='weak'
  def choose(l,h):
   z=np.minimum(V*l,V*h)+K
   if weak:z-=(1/s-1)*np.cos(Y)
   z[spans<2*A-1e-8]=-10
   return np.argmax(z,axis=0),np.max(z,axis=0)
  j,v=choose(l1,h1);k,w=choose(l2,h2)
  if typ=='low':v=np.where(V[j,np.arange(len(xs))]<0,v,-10)
  if typ=='high':v=np.where(V[j,np.arange(len(xs))]>0,v,-10)
  col=(v+w).argmax()
  t=arb(200+2*int(col))/1000
  assert t>0 and S>2*t.sin()
  def coeff(row):
   if row<len(ms):
    m=int(ms[row])
    y=t+2*m*a;R=m*a**3/3
   else:
    n=520+4*(int(row)-len(ms))-200-2*int(col)
    y=t+arb(n)/1000
    d=(y-t)/2
    assert n*50>=i+1
    if i<1000:
     R=(d*a*a+8*a**3)/3
    else:
     # worst over all possible floors
     R=arb(0)
     for m in range(max(0,n*50//(i+1)-1),n*50//i):
      R=R.max((m*a**3+(d-m*a).min(2*a)**3)/3)
     R=R.min((d*a*a+8*a**3)/3)
   assert y<b
   M=y.sin()+C*y.cos()/S
   if weak:M=y.sin()+C*y.cos()
   return y-t+y.cos()/(1 if weak else S)-R,2*t.sin()-M,M
  g,u,e=coeff(j[col]);f,v,h=coeff(k[col])
  if typ=='low':
   assert j[col]==k[col] and u<0 and S>e
  if typ=='high':assert j[col]==k[col] and u>0
  if typ=='xl':assert u<v
  if typ=='xh':assert u>v
  margin=g+f+(u*arb(str(l1))).min(u*arb(str(h1)))+(v*arb(str(l2))).min(v*arb(str(h2)))-U
  assert margin>0,(i,typ,l1,h1,l2,h2,t,margin)
  return margin
 # preliminary: X_i nonnegative, and at most 2.3
 out=[test(0,.10,0,2.3,'weak')]
 out+=[test(.5135,.5135,.5135,.5135,'low'),
       test(.537,.537,.537,.537,'high')]
 # for X1 outside interval use the sum bounds and split into slices
 out+=[test(.479,.479,.548,.595,'xl'),test(.566,.566,.461,.508,'xh')]
 # resulting bounds on Bx,X_i, formal parameters
 assert arb('1.027')*arb('.225').cos()>1 and (arb('1.074')**2+arb('.006')**2)*arb('.375').cos()**2<1
 assert (arb('.566')-C)/S < arb('.57') and (arb('.479')-C)/S > arb('.436')
 assert b-2*((arb('.566')-C)/S).atan()-arb('.381')>2*a
 return out
if __name__=='__main__':
 out=np.array([[float(x.lower()) for x in cell(i)] for i in range(8500)])
 print(len(out),np.min(out,axis=0))
