from a17 import *
for k in [10,12,18]:
 e=eq[:3]+['x8']+['x'+str(i) for i in [10,12] if i<k]+['x%d-1'%k]+eq[4:]
 print(k,singular(head+gb(e,True))[:300])
h=head.replace('poly H=h-D*z^12','poly H=h')
for n in [16]:
 e=['z','18*x8+11*x10+7*x12+2*x18+18','10*x8+14*x10+4*x12+10*x18+%d'%n,'subst(H,z,x8)']+eq[4:]
 print('extra',n,singular(h+gb(e,True))[:300])
