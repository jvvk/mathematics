from base import *
for p,r in [(17,9),(17,10),(17,11),(17,12),(19,9),(19,10),(19,11),(19,12)]:
 for j in range(8,r):
  h,e=scaled(p,r,j)
  print(p,r,j,singular(h+'option(redSB);'+gb(e+['a','D'],True)))
