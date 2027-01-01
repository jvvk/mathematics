from math import *
from scipy.optimize import minimize_scalar,brentq
def W(a,v,detail=False):
 a=radians(a);v=radians(v);b=pi/2-a/2;u=v+a;l=b-pi/3
 q=tan((b-u)/2);X=cos(b)+sin(b)*q;Y=sin(b)-cos(b)*q
 x=acos(1/(2*X)); r=tan(x)+tan((v-x)/2)
 y=atan2(X-r*sin(x),Y-r*cos(x))
 if detail:return tuple(map(degrees,(x,y,2*v-x,y-u)))
 return 2*(r+hypot(X-r*sin(x),Y-r*cos(x))-1/cos(l))
def opt(a):
 m=minimize_scalar(lambda v:W(a,v),bounds=(26.6,28),method='bounded')
 print(a,m.fun,m.x,W(a,m.x,True))
 return m.fun
if __name__=='__main__':
 print(brentq(opt,9.62,9.64))
