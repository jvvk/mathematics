from probe import *
s='ring R=19,(z,u,v),lp;poly b=-12*110*v+66*100*v^2;poly h=14*(-13*b*u-78*110*u^2+286*100*u^3)-b*z+550*z^2-1500*z^3;'
for e in [['z','subst(h,z,u) div u','subst(h,z,v) div v' if False else 'subst(h,z,v)','w*u-1'],['z','subst(h,z,u) div u','v','w*u-1']]:
 print(singular(s.replace('(z,u,v)','(w,z,u,v)')+'option(redSB);'+gb(e,True)))
