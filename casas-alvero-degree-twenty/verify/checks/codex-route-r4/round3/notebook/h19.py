from arithmetic8 import *
for p in (17,19):
 h,e=scaled(p,12)
 print(singular(h+'h;'+gb(e+['a','D','subst(H,z,0)'],True)))
for v in [(3,1,-1),(0,0,0)]:
 h,e=scaled(19,12)
 print(singular(h+'poly Q=subst(subst(subst(H,x9,'+str(v[0])+'),x10,'+str(v[1])+'),x11,'+str(v[2])+');Q;factorize(Q);'))
