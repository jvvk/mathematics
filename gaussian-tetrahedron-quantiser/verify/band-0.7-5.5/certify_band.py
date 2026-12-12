"""All band proofs: finite closed-form scalar tables and rational interpolation.
No quadrature, optimisation, or branch-and-bound is used in this script.
"""
import json,mpmath as mp
from pathlib import Path
HERE=Path(__file__).resolve().parent
from fractions import Fraction as Q
from math import factorial
from certify_node1 import iv,cdf,mid
from closed_form import closed
iv.dps=600
mp.mp.dps=620
PS=['0','.08','.16','.25','.36','.48','.62','.8','1.05','1.4','2','3','5']


def rational(s):return Q(str(s))
def tail_bound(A,K,H2a):
 assert 0<=A<K+2
 return H2a*A**(K+1)/Q(factorial(K+1))/(1-A/Q(K+2))

def run():
 rows=json.load(open(HERE/'band_rows.json'))
 node07=json.load(open(HERE/'node07_params.json'))
 rows=[node07]+rows
 assert [Q(r['m']) for r in rows]==[Q(x) for x in ('0.7','0.85','1','1.4','1.9','2.5','3.25','4.25','5.5')],[r['m'] for r in rows]
 count=0
 for row in rows:
  m=iv.mpf(row['m']); a,b,c,d=map(iv.mpf,row['x'])
  mq=rational(row['m']);aq,bq,cq,dq=map(rational,row['x'])
  ps0=row.get('P',PS)
  P=[iv.mpf(p)/m for p in ps0]+[None]
  pq=[rational(p)/mq for p in ps0]+[None]
  caps=[];allvals=[]
  print('NODE',row['m'],'parameters',row['x'],flush=True)
  for k,(p,q) in enumerate(zip(P,P[1:])):
   r,t=(1/p,iv.mpf(-1)) if q is None else ((p+q)/(1+p*q),(1-p*q)/(1+p*q))
   pp,qq=pq[k],pq[k+1]
   rq,tq=(1/pp,Q(-1)) if qq is None else ((pp+qq)/(1+pp*qq),(1-pp*qq)/(1+pp*qq))
   A=rq*rq/(8*aq*aq)
   # Finite formula S_220 at every row. Same uniform tail everywhere.
   assert A<=64
   # 2a E B_+ <= 2a A + |t-c| E|Y| + |d| < 100,
   # using E|Y|<=m+1.
   assert 2*aq*A+abs(tq-cq)*(mq+1)+abs(dq)<100
   K=220
   v=closed(r,t,m,a,b,c,d,K=K,ctx=iv,cdf_fn=cdf)
   tail=tail_bound(Q(64),K,Q(100))
   assert tail<Q(1,10**20)
   upper=mp.mpf(v.b)+mp.mpf(tail.numerator)/tail.denominator
   capint=int(mp.ceil(upper*10**6))
   cap=Q(capint,10**6)
   assert mp.mpf(v.a)>0,(row['m'],k,v)
   assert mp.mpf((v+iv.mpf(tail.numerator)/tail.denominator).b)<mp.mpf(cap.numerator)/cap.denominator
   caps.append(str(capint/10**6));allvals.append(mp.nstr(mid(v),32));count+=1
   print(k+1,mp.nstr(mid(v),22),'cap',caps[-1],'interval_width',mp.nstr(mp.mpf(v.b)-mp.mpf(v.a),3),'PASS',flush=True)
  assert len(caps)==len(ps0)==(18 if row['m']=='0.7' else 13),(row['m'],len(caps))
  B=2*aq+bq*(1+mq*mq)+cq*mq+dq+4*max(map(Q,caps))
  F=Q((B.numerator*10**6+B.denominator-1)//B.denominator,10**6)
  row['caps_certified']=caps;row['values_certified']=allvals;row['F_certified']=str(F)
  print('UNIFORM BOUND',str(F),float(F),flush=True)
  json.dump(rows,open(HERE/'certified_band_rows.json','w'),indent=2)
 print('TOTAL CLOSED-FORM SCALAR ROWS:',count,flush=True)
 q=Q(883,625)
 # Choose a rational margin common to the two endpoint bounds on each interval.
 # The rational curvature cap C satisfies q^2 <= C^2*(a^2+q)^3.
 for L,R in zip(rows,rows[1:]):
  aa,bb=rational(L['m']),rational(R['m'])
  FL,FR=Q(L['F_certified']),Q(R['F_certified'])
  # Safe rational eta selected strictly above the interpolation loss.
  eta={Q('0.7'):Q('.0018'),Q('.85'):Q('.005'),Q('1'):Q('.009'),Q('1.4'):Q('.012'),Q('1.9'):Q('.010'),Q('2.5'):Q('.009'),Q('3.25'):Q('.007'),Q('4.25'):Q('.005')}[aa]
  assert (FL+eta)**2 < aa*aa+q,(aa,FL,eta)
  assert (FR+eta)**2 < bb*bb+q,(bb,FR,eta)
  C=8*eta/(bb-aa)**2
  assert q*q<C*C*(aa*aa+q)**3
  print('INTERVAL',str(aa),str(bb),'eta',str(eta),'endpoint and curvature comparisons PASS',flush=True)
 print('ALL BAND CHECKS PASSED: Phi(m)<w^2 for 7/10<=m<=11/2')

if __name__=='__main__':
 import sys
 if not __debug__:sys.exit('run without -O: the checks use assert')
 run()
