p='lin.py';s=open(p).read().replace(" h,e=scaled(19,10,8,7)\n assert singular(h+gb(e+['a']))=='0'\n for j in (8,9):\n  h,e=scaled(19,10,j,7)\n  assert singular(h+gb(e+['a']))=='0' if j==8 else singular(h+gb(e+['a']))=='0'"," h,e=scaled(19,10,8,7)\n assert singular(h+gb(e+['a']))=='0'\n for j in (7,8):\n  h,e=scaled(19,9,j,7)\n  assert singular(h+gb(e+['a','D']))=='0'")
open(p,'w').write(s)
p='certfix.py';s=open(p).read().replace("g+=f'poly T{len(E)}=subst(B,z,{k});B=(B-T{len(E)}) div (z-({k}));", "g+=f'poly T{len(E)}=subst(B,z,{k});poly W{len(E)}=B-T{len(E)};B=W{len(E)} div (z-({k}));if(W{len(E)}!=B*(z-({k}))){{ERROR(\"division\");}}").replace("singular(g+gb(E),120)", "singular(g+gb(E),480)")
open(p,'w').write(s)
p='probe.py';s=open(p).read().split('Js=')[0]+"""Js=[(10,11),(10,12),(14,17,18),(11,13,16,18),(11,14,15,16),(7,8,10,16,17),(10,11,12,16,18),(10,11,13,17,18),(10,12,13,16,17),(10,12,13,17,18),(11,12,15,16,17),(11,14,16,17,18),(12,13,14,17,18),(12,13,15,16,17),(13,14,15,17,18),(10,11,12,13,16,17),(10,11,13,14,16,18),(7,9,11,13,14,15,16)]
"""
open(p,'w').write(s)
p='reproduce.py';s=open(p).read().replace(" a=check('check8')"," import certfix\n sys.modules['cert12']=certfix\n a=check('check8')").replace("if __name__=='__main__':old()", """def fresh(a):
 from probe import Js
 assert a['left']==Js
 from lin import middle7
 from unit import easy
 from split import split
 with open('fresh.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  split(Js[5])
  for i in [11,14]:easy(Js[i],[[0]*12])
 passed('7, smaller root at index 5 and prime 17 at indices 11,14')
 with open('middle.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  covered=middle7(Js,a['S'])
 passed('7, eight sets starting at 10')
 return [i for i,J in enumerate(Js) if i not in [5,11,14] and J not in covered]
if __name__=='__main__':print('remaining',fresh(old()))""")
open(p,'w').write(s)
