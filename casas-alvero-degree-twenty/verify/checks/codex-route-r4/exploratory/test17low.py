from probe import *
for r in (10,11,12):
 for j in range(7,r):
  h,e=scaled(17,r,j,7)
  if r!=12:
   print('D',r,j,singular(h+gb(e+['a','D'])));continue
  if j==7:continue
  print('later',j,singular(h+gb(e+['a','D'])))
