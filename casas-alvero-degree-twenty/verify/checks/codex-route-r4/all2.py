from projective import *
def patterns(I,nonzero=False):
 U=[k for k in I if k not in Js[2]]
 for y in product([1,2],repeat=len(U)-1):
  z=dict(zip(U,(1,)+y))
  if nonzero:
   if z[12]!=1:continue
   z[10]=max(z.values())+1
  yield [z.get(k,-1) for k in range(7,17) if k!=14]
def run():
 for I,d,b in table(Js[2]):
  if I in ([7,11,12,14,15,16],[7,10,11,12,14,15,16],[7,8,10,14,16],[7,8,9,10,12,14,16],[7,8,9,10,11,12,14,16]):
   print(I,flush=True)
   for t in patterns(I,10 not in I):
    print(t,flush=True);ex(Js[2],t)
 print('done')
if __name__=='__main__':run()
