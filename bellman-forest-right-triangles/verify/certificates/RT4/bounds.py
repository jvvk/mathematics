from check import *
from math import isqrt
def Q(n):return conv(n)/1000
def par(k):
 R=k+1/k
 # a^2+1=1/z^2; 2b+a=R; b^2=a^2+3/4
 a=(rt(4*R*R-9)-R)/3
 return a,(R-a)/2,1/rt(1+a*a)
def val(k,f):
 if isinstance(k,Jet):f=jet(f)
 R=k+1/k;X=rt(1+f*f)/(1+k*f)
 a=f+4*(1/X-1)/R
 return X*rt(1+a*a)
def best(k):
 l,h=100000,140000
 def slope(f):return val(Jet(k),Jet(f,1)).d
 def bis(side):
    a,b=l,h
    while b-a>1:
        m=(a+b)//2
        if side(slope(I(m*10**9))):a=m
        else:b=m
    return (a,b)
 u=bis(lambda x:x<0)[0];v=bis(lambda x:not x>0)[1]
 return I(u*10**9,v*10**9)
if __name__=='__main__':
 for i in [662,665,670,680,690,700,710,711,712,720,750,800,850,900,950,960,965,966,967,970]:
    k=Q(i);print(i,par(k)[-1],val(k,best(k)),1/rt(1+k*k/9),best(k))
