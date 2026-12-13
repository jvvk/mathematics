from finish17 import *
from t17 import run
def verify17(S):
 V=[t for c,t in S if all(t[k-7]==c for k in J) and any(t[:3])]
 assert len(V)==12 and all(all(t[k-7]!=0 for k in (8,10,17)) and t[11]==0 for t in V)
 x=fmpz_mod_poly_ctx(19).gen()
 for i,a,b in zip([8,10,12,17,18],[10,14,4,0,10],[18,11,7,0,2]):
  B,E,_=evals({k:int(k==i) for k in [8,10,12,17,18]},x)
  assert B[0]==E[0]==0 and B[1]==a and E[1]==b
  if i==17:assert B[2]==16 and E[2]==18
 head='ring R=19,(z,x8,x10,x12,x18,a),dp;option(redSB);poly h=a+144*x8*z+60*z^2;poly D=subst(h,z,1);poly H=h-D*z^12;'
 eq=['z','18*x8+11*x10+7*x12+2*x18','10*x8+14*x10+4*x12+10*x18','x8-1','subst(H,z,x10)','x12*subst(H,z,x12)','x18*subst(H,z,x18)']
 for k in [10,12,18]:
  e=eq[:3]+['x8']+['x'+str(i) for i in [10,12] if i<k]+['x%d-1'%k]+eq[4:]
  assert singular(head+gb(e))=='0'
 def point(s,e,vals):
  assert singular(s+gb(e)+''.join('reduce('+t+'-'+str(n)+',I);' for t,n in vals.items())).splitlines()==['1']+['0']*len(vals)
 point(head.replace(',a)',',a,b)'),eq+['b*(x18-1)-1'],dict(a=0,x10=0,x12=6,x18=8))
 s=head+gb(eq+['x18-1'])+'reduce(x12-1,I);reduce(x10-1,I);'
 assert singular(s).splitlines()[1:]==['0','0']
 point(head,eq+['x18-1','subst(diff(H,z),z,1)'],dict(a=8,x10=1,x12=1,x18=1))
 assert (8+144*x+60*x**2-212*x**12).derivative().derivative()(1)!=0
 h=head.replace('poly H=h-D*z^12','poly H=h')
 e=['z',eq[1]+'+18',eq[2]+'+16','subst(H,z,x8)']+eq[4:]
 point(h,e,dict(x8=1,x10=8,x12=1,x18=1,a=5))
 assert (144+120)%19
 outer();run();higher();small()
if __name__=='__main__':verify17(labels(7))
