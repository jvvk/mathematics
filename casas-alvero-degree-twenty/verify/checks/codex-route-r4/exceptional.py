from orbits import *
from ratios17 import *
def classify():
 rows=list(patterns17())
 for seq in patterns(12):
  s=basis(17,12,7,seq).split('));vdim')[0]
  for cond in ['a','subst(diff(z*H,z),z,x11)']:
   t=s+','+cond+'));vdim(I);'
   # polynomial in a dummy b separating every vector outside candidate set
   # Instead check membership by equality of the number of listed distinct points with vdim
   out=int(singular(t,180))
   if out==0:continue
   L=[t]
   for row in rows:
    if any(k!=j and (row[j-7]!=(row[k-7] if k>=8 else k)) for j,k in enumerate(seq,8)):continue
    L.append('vdim(std(I+ideal('+','.join(f'x{i}-({c})' for i,c in enumerate(row[1:],8))+')));')
   s2=t.replace('x11),dp','x11),dp')
   L.append('vdim(std(I+ideal(x8-x11,x9-2*x11,x10-2*x11,x11^2+4*x11-2)));')
   values=list(map(int,singular(''.join(L)).splitlines()))
   assert values[0]==sum(values[1:]) and values[-1] in (0,2)
   print(seq,cond,values)
 for row in rows:
  d,dbl=info(row)
  assert form(row)[0]%17
  for a in dbl:assert val(div(div(form(row,D=d),a),a),a)%17
def pivot17():
 for r in [8,9,10]:
  for j in range(7,r):
   s,e=scaled(17,r,j,7)
   t=s+gb(e+['a','D'])
   if r==10 and j==7:assert singular(t+'reduce(x8,I);reduce(x9,I);').splitlines()==['1','0','0']
   else:assert singular(t)=='0'
 for j in [8,9,10,11]:
  s,e=scaled(17,12,j,7)
  s=s.replace('poly H=h-D','poly H=h-a')
  t='subst(diff(z*H,z),z,'+('1' if j==11 else 'x11')+')'
  if j in [8,9]:e+=['subst('+('diff('*(j-7))+'h'+',z)'*(j-7)+',z,0)']
  for r in ['a',t]:
   q=s+gb(e+['a-D',r])
   if j!=10:assert singular(q)=='0'
   else:assert singular(q+('reduce((x11+3)^3,I);' if r=='a' else 'reduce(x11^3,I);')).splitlines()[1:]==['0']
def check12():
 from u12 import easy
 easy(Js[12],[[0]*12])
 classify();pivot17()
 import depth17,ee17,quad17,lower17,proj4
 for y in patterns17():
  d,dbl=info(y)
  if d or y[4]==0:continue
  for l in parts(y,dbl):depth17.test(y,l)
 quad17.orb17();quad17.late()
 lower17.lower(Js[12])
 proj4.ex(Js[12],[1,2,-1,2,-1,-1,3])
 proj4.ex(Js[12],[1,1,2,2,2,1,3])
if __name__=='__main__':check12()
