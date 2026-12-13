from base import *
def jet(i,j=8,p=19):
 J=Js[i];r=min(J)
 head,eq=scaled(p,r,j)
 F=[k for k in range(r,19) if k not in J]
 D=expansion(J)
 L={m[0]:c%19 for m,c in D.items() if c%19 and len(m)==1}
 Z={k:'0' if k<j else '1' if k==j else f'x{k}' for k in range(8,19)}
 def form(d):return add(f'{c%19}*'+'*'.join(Z[k] for k in m) for m,c in D.items() if c%19 and len(m)==d)
 V=[k for k in L if k in F]
 head=head.replace(',a)',','+','.join(Z[k] for k in V)+',a)')
 eq+=['a',form(1)]
 for k in V:eq+=[f'{Z[k]}*subst(H,z,{Z[k]})']
 return head,eq,V,form
from explorelib import expansion
if __name__=='__main__':
 for i,J in enumerate(Js):
  if min(J) not in [10,11,12]:continue
  for j in [8,9] if min(J)==11 else [8]:
   h,e,V,f=jet(i,j)
   print(i,j,J,V,flush=True)
   try:print(singular(h+gb(e,True),8),flush=True)
   except subprocess.TimeoutExpired: print('timeout',flush=True)
