from probe import *
for p,r in [(19,10),(19,11),(17,9),(17,10),(17,11),(17,12),(19,12)]:
 for j in range(8,r):
  h,e=scaled(p,r,j,7)
  e+=['a']
  if j<=10:e.append(f'subst(diff(h,z,{j-7}),z,0)' if False else 'subst('+'diff('*(j-7)+'h'+',z)'*(j-7)+',z,0)')
  print(p,r,j,singular(h+'option(redSB);'+gb(e,True))[:400])
