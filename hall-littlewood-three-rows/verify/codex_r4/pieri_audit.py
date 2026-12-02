"""Direct audit of the Gaussian inversion used in Lemma 1.
No Kostka data, vertex operators, or transition coefficients are used.
"""
import sys as _s; from pathlib import Path as _P; _s.path.insert(0,str(_P(__file__).resolve().parent))  # release: explicit path for python -I
from explore import *
from functools import cache
import signal
signal.alarm(120)
@cache
def gauss(n,k):
 if k<0 or k>n:return Z
 if k==0 or k==n:return O
 return gauss(n-1,k-1)+T**k*gauss(n-1,k)
def conjpad(lam,N):return hl.conjugate(lam)+(0,)*(N-len(hl.conjugate(lam)))
def c(lam,mu):
 N=max(lam[0] if lam else 0,mu[0] if mu else 0)+1;a=conjpad(lam,N);b=conjpad(mu,N);out=O
 for i in range(N-1):
  d=a[i]-b[i]
  if d<0:return Z
  out*=T**(d*(d-1)//2)*gauss(a[i]-b[i+1],d)
 return out
def v(lam,nu):
 N=max(lam[0] if lam else 0,nu[0] if nu else 0)+1;a=conjpad(lam,N);b=conjpad(nu,N);out=O
 for i in range(N-1):
  if not a[i]>=b[i]>=a[i+1]:return Z
  out*=gauss(a[i]-a[i+1],a[i]-b[i])
 return out
parts=[p for n in range(13) for p in hl.partitions(n)];count=0
for lam in parts:
 inter=[(nu,v(lam,nu)) for nu in parts if sum(nu)<=sum(lam)];inter=[(nu,p) for nu,p in inter if p]
 for mu in parts:
  if sum(mu)>sum(lam):continue
  got=sum((((-1)**(sum(lam)-sum(nu)))*p*c(nu,mu) for nu,p in inter),Z)
  if got!=(O if lam==mu else Z):print('VALIDATION FAILED',lam,mu,got,flush=True);sys.exit(1)
  count+=1
print('PIERI_INVERSE_AUDIT: entries=',count,'mismatches=0')
