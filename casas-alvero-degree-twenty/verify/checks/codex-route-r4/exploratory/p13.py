from proj4 import *
import inspect
s=inspect.getsource(ex).replace("=='17160'","==str(prod(range(14-n-1,14)))").replace('ex(J','verify(J')
exec(s)
for l in [[1,1,1,2,1,1,2],[1,1,1,2,1,1,3],[1,-1,-1,2,-1,-1,2],[1,-1,-1,2,-1,-1,3]]:
 print(l,flush=True)
 verify(Js[13],l)
print('ok')
