from probe import *
from flint import *
def special():
 for i in (5,17):
  slots=[9,15,18] if i==5 else [8,10,12,18]
  L='17*x9+18*x15+3*x18' if i==5 else '18*x8+11*x10+7*x12+2*x18'
  B='13*x9+15*x15+18*x18' if i==5 else '10*x8+14*x10+4*x12+10*x18'
  head='ring R=19,(z,'+','.join('x'+str(k) for k in slots)+',a),dp;option(redSB);'
  h='14*('+B+')-14*z' if i==5 else 'a-18*(-12)*12*x8*z+5*12*z^2'
  # A8=-1, b8=-12*12*x8
  if i==17:h='a+12*12*x8*z+5*12*z^2'
  for k in slots:
   hs=head+'poly h='+h+';poly D=subst(h,z,1);poly H=h-D*z^12;'
   eq=['z',L,B if i==17 else 'a']+['x'+str(j)+'-'+str(int(k==j)) if j<=k else f'x{j}*subst(H,z,x{j})' for j in slots]
   if i==17:eq+=['subst(H,z,x10)']
   print(i,k,singular(hs+gb(eq,True))[:500])
  if i==17:
   F=fq_default_ctx(19,2,'t');P=fq_default_poly_ctx(F)
   roots=[a for a,b in (P.gen()**12-1).roots()]
   for l in (False,True):
    V=[]
    for t in product([F.zero()]+roots,repeat=4):
     a,b,c,d=t
     if b==0 or next(x for x in t if x!=0)!=1:continue
     if 18*a+11*b+7*c+2*d==0 and (10*a+14*b+4*c+10*d!=0)==l:V.append(t)
    print(l,len(V),V[:10])
special()
