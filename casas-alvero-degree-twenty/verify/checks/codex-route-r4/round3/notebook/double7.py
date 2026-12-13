from check7 import *
S,js=cases(7)
F,P,R,u=next(orb for orb in orbits(9) if orb[3]==12)
for i,(J,r) in enumerate(js):
 if r!=9 or r!=min(J):continue
 b={19:-1,20:1}
 for k in range(18,8,-1):b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if k in J else 0
 print(i,b[10]*pow(b[9],-1,19)%19)
