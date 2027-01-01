"""Print the m=16 walk data for sample.cpp on standard output."""
from verify import *
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

def pack(t):
    return sum((x%16)<<(4*i) for i,x in enumerate(t))
for x in range(20):
    v=volt[x,M[x]]
    print(M[x],v[0],pack(v[1:]))
for j in range(-1,5):
    if j>=0: print(pack(mul(-2*links[j][0],W[j])))
    cuts=schedule(j)[0]
    print(len(cuts))
    for (c,a),(u,b) in cuts:
        assert c==u and abs(a-b)==1
        print(pack(c),min(a,b))
