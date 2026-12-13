from probe import *
J=Js[17]
for c,t in labels(7):
 if not(all(t[k-7]==c for k in J) and any(t[:3])):continue
 b={19:0,20:1}
 for i in range(18,6,-1):b[i]=-sum(C(20-i,k-i)*b[k]*t[i-7]**(k-i) for k in range(i+1,21))%5
 print(t,b[8],b[12],b[17])
