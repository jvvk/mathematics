from base import *
for j in [9,10,11,8]:
 h,e=scaled(19,12,j)
 h=h.replace(',a)',',s,a)')
 w='x11' if j<11 else '1'
 h+=f'poly P=z*H;poly G=(subst(P,z,{w}+z)-subst(P,z,{w})) div z;\n'
 print(j,flush=True)
 eq=e+['a','subst(G,z,s)','subst(G,z,3*s)']
 # 4+5*3=19
 print(singular(h+'option(redSB);'+gb(eq,True),240),flush=True)
