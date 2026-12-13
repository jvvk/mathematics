from arithmetic8 import *
for r in range(8,14):
 for j in range(7,r):
  h,e=scaled(19,r,j,7)
  print(r,j,singular(h+'option(redSB);'+gb(e+['a','D'],True),40),flush=True)
