"""Reproducible polygon soft-cover certificate, arb throughout certification.
The cover is piecewise constant in a(y) and piecewise affine in c(y).
Every quadrature, Poisson-tail and interpolation error is explicitly bounded.
Commands: refine [m ...], certify [m ...], status, assemble.
The mathematics is in Section 5.2 of the paper.
"""
from pathlib import Path
import sys,json,time,math
from fractions import Fraction as Q
import numpy as np
from scipy.special import chndtr, ndtr
from scipy.optimize import minimize
from flint import arb,ctx
ctx.prec=100
HERE=Path(__file__).resolve().parent
PI=arb.pi(); SQ2PI=(2*PI).sqrt(); W2=12*(arb(-1)/3).acos()**2/PI**3

def A(x):
 if isinstance(x,arb):return x
 q=Q(str(x));return arb(q.numerator)/q.denominator

def phi(x):return (-x*x/2).exp()/SQ2PI

def cdf(x):return (-x/arb(2).sqrt()).erfc()/2

def save(path,x):
 p=path.with_suffix('.tmp');p.write_text(json.dumps(x,indent=2));p.replace(path)

def rounded(x):return str(round(float(x),12))

def slabs(m,co,n):
 """Return exact rational a,b,c per cell: lambda=a rho^2+b y+c."""
 m=Q(str(m));h=Q(16,n);lo=m-8
 C=np.array(co[:6]);D=np.array(co[6:]);out=[]
 for j in range(n):
  l=lo+j*h;u=l+h;z=float((l+u)/2)
  a=max(.045,np.polynomial.polynomial.polyval(z,D))
  b=np.polynomial.polynomial.polyval(z,np.arange(1,6)*C[1:])
  c=np.polynomial.polynomial.polyval(z,C)-b*z
  out.append((l,u,Q(rounded(a)),Q(rounded(b)),Q(rounded(c))))
 return out

def float_values(m,co,n=800,p=None):
 S=slabs(m,co,n); l,u,a,b,c=np.array([[float(t) for t in row] for row in S]).T
 y=(l+u)/2;h=u-l
 P=ndtr(u-m)-ndtr(l-m);EY=m*P+np.exp(-(l-m)**2/2)/np.sqrt(2*np.pi)-np.exp(-(u-m)**2/2)/np.sqrt(2*np.pi)
 el=np.sum((2*a+c)*P+b*EY)
 if p is None: th=np.linspace(0,np.pi,161);r=np.sin(th);t=np.cos(th)
 else:r,t=np.array([[float(z) for z in vertex(*pq)] for pq in zip(p,p[1:])]).T
 rr=r[:,None];tt=t[:,None]
 al=rr**2/(8*a**2);be=al+((tt-b)*y-c)/(2*a);B=np.maximum(be,0)
 v=2*a*(B*chndtr(2*B,2,2*al)-chndtr(2*B,4,2*al)-al*chndtr(2*B,6,2*al))
 psi=np.sum(v*np.exp(-(y-m)**2/2)/np.sqrt(2*np.pi)*h,axis=1)
 return el,psi

def vertex(p,q):
 if q is None:return 1/p,Q(-1)
 return (p+q)/(1+p*q),(1-p*q)/(1+p*q)

def polygon(N=128):
 # All coordinates exact rationals; p=0 and the final infinite tangent included.
 p=[Q(0)]+[Q(rounded(math.tan(math.pi*j/(2*N)))) for j in range(1,N)]
 assert all(l<r for l,r in zip(p,p[1:]))
 return p+[None]

def refine(keys):
 seeds=json.loads((HERE/'lp_seed.json').read_text());out=json.loads((HERE/'band_plan.json').read_text()) if (HERE/'band_plan.json').exists() else {}
 for key in keys:
  m=float(key); near=min(seeds,key=lambda t:abs(float(t)-m));c0=np.array(seeds[near]['c'])
  # Smooth finite minimax objective on the exact conditional formula, sampling for design only.
  def obj(v):
   try:
    el,ps=float_values(m,v[:-1],n=240)
    return el+4*v[-1]
   except Exception:return 99
  def con(v):
   try:return v[-1]-float_values(m,v[:-1],n=240)[1]
   except Exception:return np.full(161,-99.)
  el,ps=float_values(m,c0,n=240);v0=np.r_[c0,max(ps)]
  r=minimize(obj,v0,constraints={'type':'ineq','fun':con},method='SLSQP',options={'ftol':2e-10,'maxiter':120,'disp':False})
  co=[rounded(x) for x in r.x[:-1]];el,ps=float_values(m,list(map(float,co)),n=1600,p=polygon())
  rec={'m':str(Q(key)),'coefficients':co,'float_bound':float(el+4*max(ps)),'float_margin':float(math.sqrt(m*m+float(W2.mid()))-el-4*max(ps)),'success':bool(r.success)}
  out[key]=rec;save(HERE/'band_plan.json',out);print(key,rec,flush=True)

def inner(al,be):
 """Ball enclosure for E(B-Q)_+, Q=noncentral gamma(1,A), all real B>=0."""
 if be<=0:return arb(0)
 assert be>=0 and al>=0
 # Finite nonnegative mixture k=0..K, h_k <= B.
 K=int(float(al.upper())+12*math.sqrt(float(al.upper())+1)+35)
 pm=(-al).exp();eb=(-be).exp();term=arb(1);s0=arb(0);s1=arb(0);tot=arb(0)
 for k in range(K+1):
  s0+=term;s1+=k*term
  hk=be-(k+1)+eb*((k+1)*s0-s1)
  # Intersect the known 0<=h_k<=B to reduce numerical noise, without inward float conversions.
  lo=max(arb(0),arb(hk.lower()));hi=min(arb(be.upper()),arb(hk.upper()))
  assert hi>=lo
  hh=arb((lo+hi)/2,((hi-lo)/2).upper())
  tot+=pm*hh
  term=term*be/(k+1);pm=pm*al/(k+1)
 tail=be*pm/(1-al/(K+2))
 assert 1-al/(K+2)>0
 return tot+arb(tail/2,(tail/2).upper())

def slab_data(S,m):
 mm=A(m);out=[];el=arb(0)
 for l,u,a,b,c in S:
  ll,uu,aa,bb,cc=map(A,(l,u,a,b,c));yy=A((l+u)/2);h=A(u-l)
  P=cdf(uu-mm)-cdf(ll-mm);EY=mm*P+phi(ll-mm)-phi(uu-mm)
  el+=(2*aa+cc)*P+bb*EY
  Z=arb(((ll+uu)/2).mid(),(h/2).upper())-mm
  assert Z.contains(ll-mm) and Z.contains(uu-mm), 'quadrature cell not enclosed'
  if l<=Q(m)<=u:pm=phi(arb(0))
  else:pm=max(phi(ll-mm).upper(),phi(uu-mm).upper())
  out.append((aa,bb,cc,yy,h,Z,arb(pm)))
 return el,out

def psi_cert(r,t,m,data):
 rr,tt,mm=map(A,(r,t,m));ans=arb(0);err=arb(0)
 for a,b,c,y,h,Z,pm in data:
  al=rr*rr/(8*a*a);be=al+((tt-b)*y-c)/(2*a)
  if be>0:v=2*a*inner(al,be)
  elif be<=0:v=arb(0)
  else: # midpoint B encloses 0: Lipschitz in B, safe enclosure.
   v=arb(0,max(arb(0),2*a*arb(be.upper())).upper())
  ans+=h*v*phi(y-mm)
  # h_cond'' <= (t-b)^2/(2a), |h_cond'|<=|t-b|, h_cond<=2a B_+.
  # g''=phi*(h_cond''-2z h_cond'+(z^2-1)h_cond).
  Y=Z+mm; B=al+((tt-b)*Y-c)/(2*a)
  H=max(arb(0),2*a*arb(B.upper()))
  M=pm*((tt-b)**2/(2*a)+2*abs(Z)*abs(tt-b)+abs(Z*Z-1)*H)
  err+=h**3/24*M
 R=arb(8);Ptail=(R/arb(2).sqrt()).erfc()
 # Outside slab domain lambda=0.
 tail=rr/SQ2PI*Ptail+abs(tt)*(abs(mm)*Ptail+2*phi(R))
 return ans+arb(0,err.upper())+arb(tail/2,(tail/2).upper()),err,tail

def certify(keys,n=1600,N=128):
 plan=json.loads((HERE/'band_plan.json').read_text());path=HERE/'band_progress.json';st=json.loads(path.read_text()) if path.exists() else {'nodes':{}}
 for key in keys:
  rec=st['nodes'].get(key,{})
  if rec.get('coefficients')!=plan[key]['coefficients']:rec={}
  if rec.get('certified') and rec.get('n')==n and rec.get('N')==N:continue
  m=str(Q(key));co=list(map(float,plan[key]['coefficients']));el,data=slab_data(slabs(m,co,n),m)
  ps=polygon(N);V=list(zip(ps,ps[1:]));vals=rec.get('vertices',[]) if rec.get('n')==n and rec.get('N')==N else []
  start=time.time();base=rec.get('seconds',0)
  for j in range(len(vals),len(V)):
   rr,tt=vertex(*V[j]);v,e,tail=psi_cert(rr,tt,m,data)
   # Store a decimal RATIONAL cap strictly above the ball's exact upper endpoint.
   cap=math.ceil(float(v.upper())*10**12+1)/10**12
   assert A(rounded(cap))>v
   vals.append({'cap':rounded(cap),'err_upper':str(e.upper()),'value':str(v),'r':str(rr),'t':str(tt)})
   rec={'m':m,'n':n,'N':N,'coefficients':plan[key]['coefficients'],'vertices':vals,'Elambda':str(el),'seconds':base+time.time()-start,'certified':False};st['nodes'][key]=rec;save(path,st)
   if j%16==0:print('NODE',key,'vertices',j+1,'/',N,'max cap',max(Q(v['cap']) for v in vals),'seconds',round(time.time()-start,1),flush=True)
  cap=max(A(v['cap']) for v in vals);B=el+4*cap;T=(A(m)**2+W2).sqrt();margin=T-B
  rec.update({'B':str(B),'margin':str(margin),'B_cap':rounded(math.ceil(float(B.upper())*10**10+1)/10**10),'certified':bool(margin>0)})
  assert A(rec['B_cap'])>B
  save(path,st);print('NODE COMPLETE',key,'B',B,'margin',margin,'certified',rec['certified'],flush=True)
  assert rec['certified'],('node not certified',key)

def status():
 p=HERE/'band_progress.json';st=json.loads(p.read_text()) if p.exists() else {'nodes':{}}
 for k,r in st['nodes'].items():
  rate=len(r['vertices'])/max(r['seconds'],1e-9);print(k,len(r['vertices']),'/',r['N'],'vertices','certified',r['certified'],'seconds',round(r['seconds'],1),'ETA',(r['N']-len(r['vertices']))/rate,'margin',r.get('margin'))

def assemble():
 st=json.loads((HERE/'band_progress.json').read_text())['nodes'];keys=sorted(st,key=lambda k:Q(k));assert keys==NODES,keys
 for k in keys:
  r=st[k];assert r['certified'] and r['n']==1600 and r['N']==128 and len(r['vertices'])==128,k
  B=arb(r['Elambda'])+4*max(A(v['cap']) for v in r['vertices']);assert A(r['B_cap'])>B,('B_cap below recomputed bound',k)
 q=A(Q(883,625));assert q<W2;passed=[]
 for k,l in zip(keys,keys[1:]):
  a,b=map(A,(k,l));C=q/(a*a+q)**arb('1.5');loss=C*(b-a)**2/8
  ok=st[k]['certified'] and st[l]['certified'] and all((A(st[z]['B_cap'])+loss)**2<A(z)**2+q for z in [k,l])
  print('INTERVAL',k,l,'loss',loss,'PASS' if ok else 'FAIL');passed.append(bool(ok))
 assert all(passed) and passed
 print('ALL INTERPOLATION CHECKS PASSED',keys[0],keys[-1])
NODES=['0.45','0.475','0.5','0.55','0.6','0.65','0.7']
if __name__=='__main__':
 if not __debug__:sys.exit('run without -O: the checks use assert')
 cmd=sys.argv[1];keys=sys.argv[2:] or NODES
 if cmd=='refine':refine(keys)
 elif cmd=='certify':certify(keys)
 elif cmd=='status':status()
 elif cmd=='assemble':assemble()
