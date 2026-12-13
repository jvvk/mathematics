from projective import *
from p17m7 import Epoly
def low():
 for r in [10,11]:
  for j in range(7,r):
   s,e=scaled(17,r,j,7)
   if j==9:e+=['subst(diff(diff(h,z),z),z,0)']
   e+=['a']
   if r==10 and j!=7:assert singular(s+gb(e))=='0';continue
   w='1' if j==r-1 else f'x{r-1}'
   c='subst(diff(z*H,z),z,'+w+')'
   if j!=7:
    for p in [c,'D']:assert singular(s+gb(e+[p]))=='0'
    continue
   def test(eq,ls):
    out=singular(s+gb(e+eq)+''.join('reduce('+p+',I);' for p in ls)).splitlines()
    assert out[1:]==['0']*len(ls),out
   if r==10:
    assert singular(s+gb(e+[c]))=='0'
    test(['D'],['x8','x9','subst(H,z,0)+5'])
    test(['x8-x9','11*x9^3+x9^2-x9+6'],['x9-1'])
    s=s.replace('x9,a','x9,y,a')
    test(['y*subst(H,z,y)','(-9*x9-3*y)*subst(H,z,(-9*x9-3*y)/5)'],['y-x9'])
   else:
    test(['D'],['x10','subst(H,z,0)-5'])
    test(['x8-x10','x9-x10','8*x10^4+2*x10^3+14*x10^2+2*x10+8'],['x10-1'])
    test([c],['x10^2*(x10+5)*(x10+8)^2','x9+4*x10^2+2*x10-6','x8-7*x10^4+8*x10^3+3*x10^2+2*x10-6'])
    for a in [9,12]:
     assert singular(s+gb(e+[c,'x10-'+str(a),'subst(diff(diff(H,z),z),z,x10)']))=='0'
    assert singular(s+gb(e+[c,'x10','subst(diff(H,z),z,6)']))=='0'
def run():
 import audit
 audit.run()
 import dd13,ram13,j13top
 low()
 j13top.test()
 dd13.run();ram13.run()
 J=Js[13]
 assert list(table(J))==[([11,12,13,15,16],11,15),([10,12,13,15,16],0,9),([7,9,12,13,14,15,16],11,6),([7,8,9,10,11,12,13,15,16],9,15)]
 for l in [[1,1,1,2,1,1,2],[1,1,1,2,1,1,3],[1,-1,-1,2,-1,-1,2],[1,-1,-1,2,-1,-1,3]]:ex(J,l)
 for l in product((1,2),repeat=5):
  ex(J,[*l,-1,1])
 for I,d,b in table(J):
  r=min(I)
  if r==7:continue
  U=[r]
  E=Epoly(17,I,U)
  L={14:10} if r==11 else {14:9,11:9}
  if r==11:assert not any(11 in m and m.count(11)<3 and c%17 for m,c in E.items())
  for k in range(r-2,5,-1):
   A=collect(E,L,U)
   l=min(len(m) for m,c in A.items() if c%17)
   assert l==r-k
   T=[sum(c for m,c in A.items() if len(m)==l and m.count(k)==j)%17 for j in range(l+1)]
   assert T=={(10,8):[15,4,15],(10,7):[11,1,16,6],(10,6):[2,0,0,0,0],(11,9):[7,3,7],(11,8):[13,12,5,4],(11,7):[8,2,14,2,8],(11,6):[16,0,0,0,0,0]}[r,k]
   L[k]=r-1
if __name__=='__main__':run()
