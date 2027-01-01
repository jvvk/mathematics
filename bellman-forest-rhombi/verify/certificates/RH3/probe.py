from math import *
from scipy.optimize import root,brentq
D=pi/180
def cont(a):
 b=pi/2-a/2; S=sin(b);C=cos(b)
 def f(x):return 2*cos(x)*(C+S*tan(acos(2*S*sin(x))/2))-1
 x=brentq(f,.2,.4)
 return x,b-acos(2*S*sin(x))
for i in (range(16,2,-1) if __name__=="__main__" else []):
 a=i*D/2
 x,y=cont(a)
 print(i/2,*[round(z/D,4) for z in (x,y,y-x)],round((y-x)/a,4))
