from poly import *
def check(a,t,x,y,w,arc):
 b=pi/2-a/2
 z=t-a
 r=complex(sin(w)+sin(y)*0+sin(x)-sin(y),cos(w)-cos(x)+cos(y))
 # derive: positive side integral n_x-n_y, target (sin w,cos w), thus R=(sin w+sin x-sin y,cos w-cos x+cos y)
 m=(r.conjugate()*u(b)).imag/sin(b-t-a)
 l=2*sin(t+a-y)-m
 if arc:p=z-x
 else:p=(cos(t-y)-cos(t-x))/sin(a)
 return [round(j/D,3) for j in (p,m,l)]
for aa in [8.05,7.9,7.6,7.3,7,6.8,6.68]:
 a=aa*D;t,x,y,f=opt(a)
 print(aa,t/D)
 for h in [-.8,0,.8]:
  for j in [-.8,0,.8]:
   k=.6
   print(h,j,check(a,t+(h+j)*D,x+k*j*D,y+(.8*h+k*j)*D,x-k*j*D,False))
