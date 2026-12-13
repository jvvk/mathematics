from probe import *
for r in [10,11]:
 for j in range(7,r):
  s,e=scaled(17,r,j,7)
  if j==9:e+=['subst(diff(diff(h,z),z),z,0)']
  for c in ['D','subst(diff(z*H,z),z,'+('1' if j==r-1 else f'x{r-1}')+')','subst(H,z,0)']:
   print(r,j,c,singular(s+gb(e+['a',c],True)),flush=True)
