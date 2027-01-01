from analytic import *
import sys
from pathlib import Path
from functools import lru_cache
from itertools import product
generate='--generate' in sys.argv
if generate:
 import numpy as np
 from scipy.optimize import minimize
def propose(angles,k,l):
 if lo>=530 and len(angles)>5:
  # At a collision of contacts avoid splitting mass between equivalent atoms.
  extra=angles[4]
  dist=min(abs(float(extra-a)) for a in angles[:4])
  if dist<.01:
   w=propose(angles[:4]+angles[-1:],k,l)
   w=w[:4]+[0]*(len(angles)-5)+w[4:]
   if dist<.002:return w
   t=(dist-.002)/.008
   return [round((1-t)*x+t*y) for x,y in zip(w,solve(angles,k,l))]
 return solve(angles,k,l)
def solve(angles,k,l):
 z=np.exp(1j*np.array(list(map(float,angles))))
 idx=z.imag.argsort()
 z=z[idx]
 n=len(z)
 W=np.tri(n)*z
 L=complex(float(k),-float(l))
 B=np.array([z.real,z.imag])
 trial=np.full(n,.3/(n-1));trial[-1]=.8
 res=minimize(lambda m:-m.sum(),trial,jac=lambda m:-np.ones(n),bounds=[(0,None)]*n,constraints=[dict(type='eq',fun=lambda m:B@m-[L.real,-L.imag],jac=lambda m:B),dict(type='ineq',fun=lambda m:1-abs(L+W@m)**2,jac=lambda m:-2*((L+W@m).conjugate()[:,None]*W).real)],method='SLSQP',tol=1e-11)
 return [max(0,round(float(v)*unit)) for v in res.x[idx.argsort()]]
unit=10**13
N=2**16
@lru_cache(None)
def center(i):
 A=(lo+(hi-lo)*R(i)/N)/100
 a=A*D
 r=root(a)
 t,x,y,s,k,l=data(a,r)
 return A,a,r,t,k,l,formula(a,r)
def geometry(i,j,h):
 A,a,r,t,k,l,f=center(i)
 # affine predictors for r,t
 L=(R('18.307')+R('.205')*(R('5.9')-A))*D+R('.555')*a
 H=(R('30.258')+R('.648')*(R('5.9')-A))*D-R('.555')*a
 p=L-a*j/N
 q=H+a*h/N
 M=D*R('26.96')
 extras=[[p+2*a],[q-a],[L+a,H]] if lo>=484 else [[L,p+2*a],[H+a,q-a],[L+a,H,M],[L+a,H,M-a,M+a]]
 if lo<R('482.35'):
  block=[D*R(v) for v in ('26.78','26.90','27.02')]
  extras=extras[:2]+[[L+a,H]+block]+[[L+a,H,m-a,m+a] for m in block]
 return [p,p+a,q,q+a]+extras[mode]+[90*D-a/2],(p-r)/D,(q-t)/D
@lru_cache(None)
def corner(pt):
 ang=geometry(*pt)[0]
 A,a,r,t,k,l,f=center(pt[0])
 if generate:
  w=propose(ang,k,l)
  print(*pt,*w,file=out)
 else:w=weights[pt]
 assert len(ang)==len(w) and min(w)>=0 and sum(w)<2*unit
 X=[v.cos()*m/unit for v,m in zip(ang,w)]
 Y=[v.sin()*m/unit for v,m in zip(ang,w)]
 m=norm(sum(X)-k,sum(Y)-l)
 x,y=k,-l
 for i in sorted(range(len(w)),key=lambda i:float(ang[i])):
  x+=X[i];y+=Y[i]
  m=m.max(norm(x,y)-1)
 # verify order (ties need no particular ordering)
 order=sorted(range(len(w)),key=lambda i:float(ang[i]))
 assert all(ang[i]<ang[j] or abs(ang[i]-ang[j])<R('1e-24') for i,j in zip(order,order[1:]))
 assert all(0<v<90*D for v in ang) and sum(X)+k<R('.7') and sum(Y)-l<R('.01') and norm(k,l)<1
 margin=(R(sum(w))/unit-f)/R('2.26')-m-R('1e-20')
 if not margin>0:
  print('FAIL',lo,mode,pt,A,geometry(*pt)[1:],margin,flush=True)
  raise ValueError
 return w,margin.lower(),ang
def check(bounds):
 pts=list(product(*bounds))
 # predictor error separately certified for all A
 if max(abs(v).upper() for i,j,h in pts for v in offsets(i,j,h))<rad-R('.003'):
  counts[0]+=1;return
 data=list(map(corner,pts))
 margin=min(row[1] for row in data)
 err=[]
 for j in range(3):
  mask=4>>j
  e=R(0)
  for i in range(len(data[0][0])):
   d=max(abs(row[2][i]-data[k^mask][2][i]).upper() for k,row in enumerate(data) if not k&mask)
   if d==0:continue
   m=max(row[0][i] for row in data)
   jump=max(abs(row[0][i]-data[k^mask][0][i]) for k,row in enumerate(data) if not k&mask)
   e+=d*(2*jump+m*d)/(8*unit)
  if j==0:e+=R('.75')*((hi-lo)*(bounds[0][1]-bounds[0][0])*D/(100*N))**2/8
  err.append(e)
 if sum(err)+R('1e-20')<margin:
  counts[1]+=1;return
 j=max(range(3),key=lambda j:float(err[j]))
 i,h=bounds[j]
 assert h-i>=2
 mid=(i+h)//2
 for t in [(i,mid),(mid,h)]:check(bounds[:j]+[t]+bounds[j+1:])
def offsets(i,j,h):
 A=(lo+(hi-lo)*R(i)/N)/100
 return A*(R('.555')-R(j)/N),A*(R(h)/N-R('.555'))
bands=[(R('482.3'),R('482.4'),'.04'),(R('482.4'),484,'.04'),(484,487,'.06'),(487,493,'.1'),(493,505,'.15'),(505,530,'.20'),(530,590,'.22')]
if __name__=='__main__':
 for lo,hi,radius in bands:
  rad=R(radius)
  center.cache_clear()
  for mode in range(6 if lo<R("482.35") else 4 if lo<484 else 3):
   name=('s' if lo==530 else '')+('4823' if lo<R('482.35') else '4824' if lo<484 else str(lo))+'_'+str(mode)
   if len(sys.argv)>1+int(generate) and name not in sys.argv and str(lo) not in sys.argv:continue
   file=Path('weights')/(name+'.txt')
   if generate:out=file.open('w')
   else:
    weights={}
    for row in file.read_text().splitlines():
     i,j,h,*w=map(int,row.split())
     weights[i,j,h]=w
   counts=[0,0]
   corner.cache_clear()
   check([(0,N)]*3)
   if generate:out.close()
   print(name,*counts,corner.cache_info().currsize,flush=True)
