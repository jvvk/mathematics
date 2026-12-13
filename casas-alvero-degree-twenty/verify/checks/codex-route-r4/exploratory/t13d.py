from probe import *
for r in [10,11]:
 for j in range(7,r):
  s,e=scaled(17,r,j,7)
  if j==9:e+=['subst(diff(diff(h,z),z),z,0)']
  if r==10:
   if j==7:print(singular(s+gb(e+['a','x8-x9','11*x9^3+x9^2-x9+6'],True)))
   else:print('later',j,singular(s+gb(e+['a'],True)))
  else:
   if j==7:
    print(singular(s+gb(e+['a','D'],True)+'reduce(subst(H,z,0),I);'))
    print(singular(s+gb(e+['a','x8-x10','x9-x10','8*x10^4+2*x10^3+14*x10^2+2*x10+8'],True)))
   if j==10:print(s)
