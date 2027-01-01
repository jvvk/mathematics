import numpy as np
U,V=np.meshgrid(np.linspace(.68,1,300),np.linspace(.396,.604,200))
for p in [.094,.096,.097,.098,.1]:
 for t in [0,.05,.1,.13]:
  G=np.ones_like(U)
  for i in range(7):
   R=2+G/2-np.sqrt((2+G/2)**2-2)
   G=np.maximum(1,np.sqrt(U*U+R*R))
  h=(G*G-U*U-.25)/4
  g=np.ones_like(U)
  for i in range(6):g=np.sqrt((U-t*(g-G))**2+V*V+4*p)
  D=g-G
  margin=h*D+G*D*D/4+D**3/12+.86*(.5-V)**2-1.055*(.5-R)**2
  j,k=np.unravel_index(margin.argmin(),margin.shape)
  print(p,t,'%.6f %.4f %.4f'%(margin.min(),U[j,k],V[j,k]))
