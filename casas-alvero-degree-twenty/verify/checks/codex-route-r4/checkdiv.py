from probe import *
from certfix import *
h,e=scaled(19,12)
h=h.replace(',a)',',s,a)').replace('poly H=h-D','poly H=h-a')
L=['1','x9','x10','x11','s+x11','3*s+x11']
for change in [False,True]:
 g=h+'poly B=H;\n'
 E=['z','a-D']
 for k in L:
  t='T'+str(len(E))
  num='(B-'+t+')' if change else 'B'
  g+=f'poly {t}=subst(B,z,{k});poly W{len(E)}=B;B={num} div (z-({k}));size(W{len(E)}-{t}-B*(z-({k})));\n'
  E.append(t)
 print(change,singular(g))
 print(singular(g+gb(E),300))
