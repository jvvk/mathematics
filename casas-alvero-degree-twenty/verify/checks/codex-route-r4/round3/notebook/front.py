from arithmetic8 import *
from initial import cases
for j in [8,9,7]:
 h,e=scaled(19,10,j,7)
 print(singular(h+'option(redSB);'+gb(e+['a'],True)+gb(e+['a','subst(H,z,0)'],True)),flush=True)
S,js=cases(7)
for i,(J,r) in enumerate(js):
 if r<=9 and min(J)==r:continue
 if 18 not in J:continue
 rows=[]
 for t in product(*[[1] if i in J else [0,1] for i in range(7,17)]):
  b={20:1,19:-1,18:1,17:-1}
  for k in range(16,6,-1):
   b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if t[k-7] else 0
  if sum(C(20,k)*b[k] for k in b)%289:continue
  rows.append(''.join(map(str,t)))
 print(J,'17' if 17 in J else '-',len(rows),rows[:3])
