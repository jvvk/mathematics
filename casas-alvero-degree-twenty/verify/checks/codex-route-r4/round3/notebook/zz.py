from base import *
for idx in [14,15]:
 J=Js[idx]
 for I in [[9],[8,9,12]]:
  if idx==15 and 8 in I:continue
  b={20:1,19:0,18:0,17:-1}
  for k in range(16,7,-1):b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if k in I else 0
  print(idx,I,[b[k]%17 for k in range(8,18)])
  for k in [19,8,12,15]:
   if k in I or k in J:continue
   a={20:0,19:-int(k==19),18:0,17:3*int(k==19)}
   for j in range(16,7,-1):
    a[j]=-sum(C(20-j,l-j)*a[l] for l in range(j+1,21)) if j in I else -(20-j)*b[j+1]*int(j==k or (j in J and k==19))
   print(k,(sum(C(20,i)//17*a[i] for i in range(8,17))+(C(20,17)-1)//17*a[17]-(20-3)//17*int(k==19))%17)
