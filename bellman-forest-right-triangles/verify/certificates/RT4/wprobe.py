from math import *
from scipy.optimize import minimize_scalar
def W(k,f,verbose=False):
 R=k+1/k;X=hypot(1,f)/(2+2*k*f);h=(1-2*X)/R;H=h+X*f;B=X*H/(H+h);L=2*hypot(X,h+H)
 if verbose:
    pts=[(-X,h),(-B,0),(0,H),(B,0),(X,h)]
    for a in [pi,atan(f),-atan(f),pi-atan((H+h)/X),pi+atan((H+h)/X)]:
        def ss(u):
            return sum(max((A*cos(u)+D*sin(u))*x+(D*cos(u)-A*sin(u))*y for x,y in pts) for A,D in [(1,k),(-1,1/k),(0,-R)])
        print([round(ss(u),7) for u in [pi+a,atan(k)+a,atan(k)+a-pi/2]],end=' ')
 return L
def best(k):return minimize_scalar(lambda f:W(k,f),bounds=(.06,.18),method='bounded',options={'xatol':1.e-11}).x
if __name__=='__main__':
 for k in [.66,.67,.68,.69,.7,.72,.75,.8,.85,.9,.95,.97]:
    f=best(k);print(k,f,W(k,f));W(k,f,True);print()
