from probe import *
from flint import *
def tests():
 for r in [9,10]:
  for j in range(7,r):
   h,e=scaled(19,r,j,7)
   assert singular(h+gb(e+['a','D']))=='0'
 for j in [8,9]:
  h,e=scaled(19,11,j,7)
  t='subst(diff(h,z),z,0)' if j==8 else 'subst(diff(diff(h,z),z),z,0)'
  out=singular(h+gb(e+['a',t])+('reduce(x10-10,I);' if j==9 else ''))
  assert out==('0' if j==8 else '1\n0')
 s='ring R=19,(z,u,v),dp;poly b=-12*110*v+66*100*v^2;poly h=14*(-13*b*u-78*110*u^2+286*100*u^3)-b*z+550*z^2-1500*z^3;'
 e=['z','subst(h,z,u) div u','v*subst(h,z,v)']
 assert singular(s+gb(e+['u','subst(h,z,v)'])+'reduce(v^4,I);').splitlines()[1:]==['0']
 for c in ['v','subst(h,z,v)']:
  t=s.replace('(z,u,v)','(z,u,v,w)')+gb(e+[c,'w*u-1'])
  out=singular(t+'reduce(v^4-3*v^3+9*v^2+3*v-9,I);reduce(u+9*v^3-2*v^2+3*v-1,I);reduce(u-7,I);').splitlines()
  assert out[3]=='0' if c=='v' else out[1:3]==['0','0']
  assert singular(t+'reduce(subst(h,z,2),I);').splitlines()[1]!='0'
 x=fmpz_mod_poly_ctx(19).gen()
 def g(R):
  q=x
  B={12:q*R,11:1}
  for i in [10,9]:B[i]=-sum(C(20-i,k-i)*v*(10 if i==10 else 1)**(k-i) for k,v in B.items())
  def A(z):return sum(C(20,i)//19*v*z**(i-7) for i,v in B.items())
  return ((20-q)*A(10)-(20-10*q)*10**12*A(1))[1]
 assert g(0)==17 and g(10)==10
if __name__=='__main__':tests()
