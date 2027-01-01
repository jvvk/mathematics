from path import *
def arc(a,v,detail=False):
 a=radians(a);v=radians(v);b=pi/2-a/2;u=v+a;l=b-pi/3
 q=tan((b-u)/2);X=cos(b)+sin(b)*q;Y=sin(b)-cos(b)*q
 x=acos(1/(2*X))
 def calc(r,final=False):
  Hx=cos(r)-sin(r)*tan((v-r)/2);Hy=sin(r)+cos(r)*tan((v-r)/2)
  y=atan2(Hx-X,Y-Hy)
  if not final:return y+r-2*v
  if detail:return tuple(map(degrees,(x,r,y,2*v-x,y-u)))
  return 2*(tan(x)+(r-x)+tan((v-r)/2)+hypot(Hx-X,Y-Hy)-1/cos(l))
 r=brentq(calc,x-.3,x+.3)
 return calc(r,True)
def optarc(a):
 m=minimize_scalar(lambda v:arc(a,v),bounds=(26.9,29.5),method='bounded')
 print(a,m.fun,m.x,arc(a,m.x,True))
 return m.fun
if __name__=='__main__':
 print(brentq(optarc,9.62,9.64))
