from extra7 import *
from flint import *
J=(8,10,11,13,14,16,18)
F=fq_default_ctx(17,2,'a');P=fq_default_poly_ctx(F);z=P.gen()
a=next(t for t,k in (z**3-1).roots() if t!=1)
def calc(Y):
 b={19:-Y[8],20:1}
 for k in range(18,6,-1):b[k]=-sum(C(20-k,i-k)*b[i]*(Y[8] if k in J else Y[k])**(i-k) for i in range(k+1,21))
 E=sum((C(20,k)-(C(3,k-17) if k>=17 else 0))//17*b[k] for k in b)
 return b,E
for t in [F.zero(),a]:
 Y={7:t+z*0,8:z*0,9:z*0+1,12:z*0,15:z*0+t*t,17:z*0+1}
 print('base',t,calc(Y)[0][7][0])
 for k in [7,8,12,15]:
  print(k,calc({**Y,k:Y[k]+z})[1].truncate(4))
 if t:
  print('corr',calc({**Y,8:z,7:t+(1-t)*z,15:t*t+(1-t*t)*z})[1].truncate(4))
print(calc({**Y,8:z,7:z,15:0})[1].truncate(4))
from arithmetic8 import scaled,gb,singular
h,e=scaled(17,9,7,7)
print(h,e,singular(h+gb(e+['a','D'],True)+gb(e+['a','subst(H,z,0)'],True)))
hh=h.replace(',a)',',a,y)')
print(singular(hh+'option(redSB);'+gb(e+['a','subst(H,z,x8)','y*subst(H,z,y)','2+13*x8+5*x8^2+3*y^2'],True)))
