from orbits import *
for r in [10,11]:
 h,e=scaled(17,r,7,7)
 print(singular(h+gb(e+['a','D'],True)))
for seq in reversed(list(patterns(12))):
 s=basis(17,12,7,seq).split('));vdim')[0]+',subst(diff(z*H,z),z,x11)));vdim(I);'
 try:
  out=singular(s,110)
  print(seq,out)
 except Exception:print('timeout',seq)
