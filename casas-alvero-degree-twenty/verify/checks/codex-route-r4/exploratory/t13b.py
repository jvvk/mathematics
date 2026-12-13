from probe import *
s,e=scaled(17,11,7,7)
c='subst(diff(z*H,z),z,x10)'
for a in ['D','x10','x8-x10','x9-x10','x10-1','x8-1','x9-1','x8-x9','x8','x9']:
 print(a,singular(s+gb(e+['a',c,a],True)))
s,e=scaled(17,10,7,7)
s=s.replace('x9,a','x9,y,a')
e+=['a','y*subst(H,z,y)','(-9*x9-3*y)*subst(H,z,(-9*x9-3*y)/5)']
for a in ['0','y-x9','x9','D','x8-x9']:
 print(a,singular(s+gb(e+[a],True)),flush=True)
