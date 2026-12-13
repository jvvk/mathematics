from probe import *
from special import *
head='ring R=19,(z,x8,x10,x12,x18,a),dp;option(redSB);poly h=a+12*12*x8*z+5*12*z^2;poly D=subst(h,z,1);poly H=h-D*z^12;'
eq=['z','18*x8+11*x10+7*x12+2*x18','10*x8+14*x10+4*x12+10*x18','x8-1','subst(H,z,x10)','x12*subst(H,z,x12)','x18*subst(H,z,x18)']
for ext in [['D'],['x10-1'],['a'],['diff(H,z)']]:
 print(ext,singular(head+gb(eq+ext,True))[:300])
print(singular(head+'ideal I=std(ideal('+','.join(eq)+'));I;')[:600])
