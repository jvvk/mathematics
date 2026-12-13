from series import *
from base import Js
from explorelib import *
J=Js[12]
F=fq_default_ctx(19,1,'a');P=fq_default_poly_ctx(F)
S=[t for c,t in labels() if t[:2]!=(0,0) and all(t[k-8]==c for k in J)]
for l in open('points.out'):
 if not l.startswith('('):continue
 import ast
 u,v,w,s,a=ast.literal_eval(l)
 z=P.gen()
 Y={8:F(1),9:F(u),10:F(v),11:F(w),14:F(w+s),18:F(w+3*s)}
 b={12:F(1)}
 for k in range(11,7,-1):b[k]=-sum(C(20-k,j-k)*b[j]*Y[k]**(j-k) for j in range(k+1,13))
 H=sum(C(20,k)//19*b[k]*z**(k-8) for k in b)-a*z**11
 print(Y,'gcd',H.gcd(H.derivative()),H(0))
 if v==0:continue
 print('compatible',sum(all((a!=0 or t[i-8]==0) and (a!=b or t[i-8]==t[j-8]) for i,a in Y.items() for j,b in Y.items()) for t in S))
 try:print([len(list(series(J,Y,P,d,expansion(J)))) for d in (1,2,3)])
 except RuntimeError:print('singular')
