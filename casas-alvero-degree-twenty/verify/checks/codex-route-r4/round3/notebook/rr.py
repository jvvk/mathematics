from base import *
h,e=scaled(19,12)
h=h.replace(',a)',',s,a)')
h=h.replace('poly H=h-D','poly H=h-a')
h+='poly P=z*H;poly G=(subst(P,z,x11+z)-subst(P,z,x11)) div z;\n'
eq=e+['a-D','subst(G,z,s)','subst(G,z,3*s)']
for t in ('x9','x9-1','x10','x10-1','x10-x9','x11','x11-1','x11-x9','x11-x10','s+x11','s+x11-1','s+x11-x9','s+x11-x10','3*s+x11','3*s+x11-1','3*s+x11-x9','3*s+x11-x10'):
 print(t,flush=True)
 try:print(singular(h+'option(redSB);'+gb(eq+[t],True),8),flush=True)
 except subprocess.TimeoutExpired:print('timeout')
# distinct all six nonzero
g=h+'poly B=H;\n'
E=['z','a-D']
for k in ['1','x9','x10','x11','x11+s','x11+3*s']:
 g+=f'poly T{len(E)}=subst(B,z,{k});B=B div (z-({k}));\n'
 E.append(f'T{len(E)}')
print('distinct',flush=True)
print(singular(g+'option(redSB);'+gb(E,True),240))
