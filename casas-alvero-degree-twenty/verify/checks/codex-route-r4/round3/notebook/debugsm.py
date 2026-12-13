import p17m7 as p
from flint import *
p.J=(8,10,11,13,14,16,18)
z=fq_default_poly_ctx(fq_default_ctx(17,2,'a')).gen()
for v in [(1,1,0,0),(1,0,0,1),(0,1,0,1),(1,1,1,1),(0,1,1,0)]:
 Y=dict(zip([7,8,12,15],[x*z for x in v]));Y[9]=Y[17]=z**0
 print(v,p.calc(Y)[1].truncate(3))
h,e=p.scaled(17,9,7,7); print(p.singular(h.replace(',a)',',a,y)')+p.gb(e+['a','subst(H,z,x8)','y*subst(H,z,y)','2+13*x8+5*x8^2+3*y^2-6*x8*y'],True)))
