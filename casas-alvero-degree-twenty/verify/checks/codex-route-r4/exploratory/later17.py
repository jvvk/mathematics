from probe import *
for j in [8,9,10,11]:
 h,e=scaled(17,12,j,7)
 h=h.replace('poly H=h-D','poly H=h-a')
 t='subst(diff(z*H,z),z,'+('1' if j==11 else 'x11')+')'
 if j in [8,9]:
  a='subst('+('diff('*(j-7))+'h'+',z)'*(j-7)+',z,0)'
  e+=[a]
 print(j,singular(h+gb(e+['a-D',t],True))[:500])
