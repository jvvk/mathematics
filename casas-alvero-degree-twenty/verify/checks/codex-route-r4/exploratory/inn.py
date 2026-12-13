from probe import *
s='ring R=19,(u,v,z),dp;poly b=-12*v-66*v^2;poly h=14*(-13*b*u-78*u^2-286*u^3)-b*z+5*z^2+15*z^3;'
print(singular(s+gb(['z','subst(h,z,u) div u','v*subst(h,z,v)'],True)))
