from initial import *
J=(7,8,10,16,17)
V=[t for c,t in labels(7) if all(t[k-7]==c for k in J)]
for group in [[9,15,18],[9,18],[9,15]]:
 U=[t for t in V if all(t[k-7]==0 for k in group)]
 print(group,len(U),U[:1])
