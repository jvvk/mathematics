import itertools
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

M=lambda A,B: tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2))%3 for j in range(2)) for i in range(2))
a=((2,0),(0,1)); b=((0,1),(2,2)); I=((1,0),(0,1))
G={I}; fr=[I]
while fr:
    x=fr.pop(); 
    for g in (a,b):
        y=M(x,g)
        if y not in G: G.add(y); fr.append(y)
print('|G|',len(G), 'b^3=I', M(M(b,b),b)==I, 'a^2=I', M(a,a)==I)
cos=lambda g: frozenset([g,M(g,b),M(M(g,b),b)])
V=list({cos(g) for g in G}); idx={c:i for i,c in enumerate(V)}
adj=[set() for _ in V]
for g in G: adj[idx[cos(g)]].add(idx[cos(M(g,a))])
print('|X|',len(V),'degrees',sorted({len(s) for s in adj}))
# multigraph degree check with multiplicity
from collections import Counter
mult=[Counter() for _ in V]
for c in V:
    for g in c: mult[idx[c]][idx[cos(M(g,a))]]+=1
print('deg with multiplicity', {sum(m.values()) for m in mult})
n=len(V)
def ham(path,seen):
    if len(path)==n: return path[0] in adj[path[-1]]
    return any(ham(path+[w],seen|{w}) for w in adj[path[-1]] if w not in seen)
print('X Hamiltonian:', ham([0],{0}))
