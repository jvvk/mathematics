from math import *
from scipy.optimize import brentq
def shape(t):
 k=tan(t);c=cos(t);s=sin(t);r=1/k;R=k+r
 def fun(a,ret=False):
    sa=sin(a);ca=cos(a);h=tan(a/2)
    b=asin((r*ca-sa)/2);d=min(b,2*t-b)
    sb=sin(b);cb=cos(b);sd=sin(d);cd=cos(d)
    j=tan((b-d)/4)
    f=(k-sd-j*cd)/cb
    z=(1-cd+j*sd+f*sb)/R
    X=1-r*z;y=(k-h)/R
    if not ret:return z*ca-(X-2*y)*sa
    H=cd-cb;A=c*H;I=(2*(sd-sa)+(k-r)*(ca-cd))/R
    q=(2*sa-r*H)/R;p=cb-H-I-q;g=(d-a)/R
    L=p+q+2*(g+A)
    return [a,b,d,p,q,A,L,z,X,y,f/R,j/R]
 a=brentq(fun,.21,.43)
 return fun(a,True)
if __name__=='__main__':
 for u in [30,30.1,31,32,33,33.8,34,35]:
    t=radians(u);a,b,d,*vals=shape(t)
    print(u,*[round(v,7) for v in [degrees(a),degrees(b),degrees(d)]+vals])
def bounds(t):
 import numpy as np
 a,b,d,p,q,A,_,*rest=shape(t)
 k=tan(t);c=cos(t);s=sin(t);r=1/k;R=k+r
 H=A/c
 g=(d-a)/R;I=(sin(d)-sin(a))/R;J=(cos(a)-cos(d))/R
 U=I-r*J+1j*(r*I+J);V=I+k*J+1j*(J-k*I);F=R*(J-1j*I)
 left=[U,p*(1+1j*r),V,H,q*(1-1j*k),H*(1-1j*r),F,-2j*sin(a)]
 right=[F.conjugate(),H*(1+1j*r),p*(1+1j*k),V.conjugate(),H,q*(1-1j*r),U.conjugate(),-1j*R*(p-q)]
 for arr in [left,right]:
    print(' '.join('%d%d:%.4f'%(i+1,j+1,abs(sum(arr[i:j+1]))) for i in range(8) for j in range(i,8) if abs(sum(arr[i:j+1]))>=.9999999))
