from base import *
for p in [17,19]:
 for j in [8,9,10,11]:
  head,eq=scaled(p,12,j)
  for k in range(11,max(j,9)-1,-1):
   u=f'x{k}' if j<k else '1'
   eq0=eq+['a',f'subst(diff(z*H,z),z,{u})']
   print(p,j,k,singular(head+'option(redSB);'+gb(eq0,True)),flush=True)
   eq.append(f'{u}-'+(f'x{k-1}' if j<k-1 else '1' if j==k-1 else '0'))
