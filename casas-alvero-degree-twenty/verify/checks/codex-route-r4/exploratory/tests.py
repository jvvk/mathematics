from probe import *
def test(p,r,j,cond):
 h,e=scaled(p,r,j,7)
 h=h.replace('poly H=h-D','poly H=h-a')
 x='1' if j==r-1 else 'x'+str(r-1)
 e+=['a-D',{'d':'a','s':f'subst(diff(z*H,z),z,{x})','l':'subst(H,z,0)'}[cond]]
 try: print(p,r,j,cond,singular(h+'option(redSB);'+gb(e,True),75),flush=True)
 except Exception as exc:print('error',str(exc))
for p,r in [(19,10),(19,11),(17,9),(17,12),(19,12)]:
 for j in range(r-1,6,-1):
  for c in ['d','s']:test(p,r,j,c)
