import numpy as np
from math import log,pi
P=[[1,0,0,-1,0,-1,0,-1,0,0,1],[1,1,0]+[-1]*5+[0,1,1],[1,0,-1,0,1,0,-1,0,0,-1,0,0,-1,0,1,0,-1,0,1],[1,1,0]+[-1]*5+[0]+[1]*5+[0]+[-1]*5+[0,1,1],list(map(int,open('input9').readlines()[1].split()))]
def roots(p):
 z=np.roots(p)
 return np.array([a for a in z if (abs(a)<.999999 and a.imag>=0) or abs(abs(a)-1)<1e-6 and a.imag>0])
def mat(p):
 z=roots(p)
 def col(i):
  a=z**(i-.5)+z**(.5-i)
  return np.r_[a.real,a.imag[abs(a.imag)>-1][(abs(z)<.999999)&(z.imag>0)]]
 return np.array([col(i) for i in range(1,401)])
if __name__=='__main__':
 for k,p in enumerate(P,5):
  z=roots(p)
  M=np.prod(np.maximum(1,abs(np.roots(p))))
  a=mat(p)
  n=len(p)//2
  print(k,'M=',M,'entropy=',log(k)-(k-1)*log(M))
  det=np.linalg.slogdet(a[:n])[1]
  for r in [n,20,30,40,50,60,80,100,120,150,200,250,300]:
   l=sum(np.log(np.abs(np.linalg.qr(a[:r])[1].diagonal())))-det
   print(r,round(l,2),round(r*log(k)-(k-1)*(l+n/2*log(2*pi/k))+n/2*log(k),2))
