"""Finite closed forms for quadratic soft-cover terms. No quadrature.
The formula and the truncation bound are in Section 5.1 of the paper.
"""
import mpmath as mp
from math import factorial
def approx(x):return float(x.a) if hasattr(x,"a") else float(x)

def poly_mul(p,q):
 r=[0]*(len(p)+len(q)-1)
 for i,x in enumerate(p):
  for j,y in enumerate(q):r[i+j]+=x*y
 return r

def cdf(x):return mp.erfc(-x/mp.sqrt(2))/2

def normal_moments(mean,var,lo,hi,n,cdf_fn=cdf,ctx=mp):
 sd=ctx.sqrt(var)
 zl,zh=(lo-mean)/sd,(hi-mean)/sd
 dl=ctx.mpf(0) if approx(lo)==float("-inf") else ctx.exp(-zl*zl/2)/(ctx.sqrt(2*ctx.pi)*sd)
 dh=ctx.mpf(0) if approx(hi)==float("inf") else ctx.exp(-zh*zh/2)/(ctx.sqrt(2*ctx.pi)*sd)
 # select tails to avoid cancellation
 if approx(zh)<0:J0=cdf_fn(zh)-cdf_fn(zl)
 elif approx(zl)>0:J0=cdf_fn(-zl)-cdf_fn(-zh)
 else:J0=cdf_fn(zh)-cdf_fn(zl)
 out=[J0]
 for j in range(1,n+1):
  left=ctx.mpf(0) if approx(lo)==float("-inf") else lo**(j-1)*dl
  right=ctx.mpf(0) if approx(hi)==float("inf") else hi**(j-1)*dh
  v=mean*out[j-1]+var*(left-right)
  if j>=2:v+=(j-1)*var*out[j-2]
  out.append(v)
 return out

def closed(r,t,m,a,b,c,d,K=40,ctx=mp,cdf_fn=cdf):
 """Poisson partial sum k=0,...,K of Psi(r,t). Assumes 0<=b<a."""
 A=r*r/(8*a*a); alpha=(t-c)/(2*a); beta=b/(2*a); gamma=A-d/(2*a)
 if approx(beta)>0:
  disc=alpha*alpha+4*beta*gamma
  if approx(disc)<=0:return ctx.mpf(0)
  lo=(alpha-ctx.sqrt(disc))/(2*beta); hi=(alpha+ctx.sqrt(disc))/(2*beta)
 else:
  root=-gamma/alpha
  lo,hi=(root,ctx.mpf("inf")) if approx(alpha)>0 else (ctx.mpf("-inf"),root)
 J=normal_moments(m,ctx.mpf(1),lo,hi,2,cdf_fn,ctx)
 v=1-2*beta; M=(m-alpha)/v; var=1/v
 tilt=ctx.exp(-gamma-m*m/2+(m-alpha)**2/(2*v))/ctx.sqrt(v)
 L=normal_moments(M,var,lo,hi,2*K,cdf_fn,ctx)
 Q=[gamma,alpha,-beta]; power=[ctx.mpf(1)]; R=[]
 for j in range(K+1):
  R.append(tilt*sum(q*L[n] for n,q in enumerate(power))/factorial(j))
  power=poly_mul(power,Q)
 pm=ctx.exp(-A); ans=ctx.mpf(0)
 for k in range(K+1):
  H=gamma*J[0]+alpha*J[1]-beta*J[2]-(k+1)*J[0]+sum((k+1-j)*R[j] for j in range(k+1))
  ans+=pm*H
  pm*=A/(k+1)
 return 2*a*ans

if __name__=='__main__':
 mp.mp.dps=200
 P=list(map(mp.mpf,['0','.08','.16','.25','.36','.48','.62','.8','1.05','1.4','2','3','5']))+[None]
 a,b,c,d=map(mp.mpf,['.152','.034','.594','.262'])
 for p,q in zip(P,P[1:]):
  r,t=(1/p,mp.mpf(-1)) if q is None else ((p+q)/(1+p*q),(1-p*q)/(1+p*q))
  v=closed(r,t,mp.mpf(1),a,b,c,d)
  print(str(p),str(q),mp.nstr(v,32),flush=True)
