import networkx as nx
from itertools import combinations
from collections import Counter
from functools import lru_cache

def canon(F): return tuple(sorted(tuple(sorted(e)) for e in F))
def remove(F,S): return tuple(e for e in F if not S.intersection(e))
@lru_cache(None)
def vc(F):
    return 0 if not F else 1+min(vc(remove(F,{v})) for v in F[0])
@lru_cache(None)
def game(F):
    if not F: return 0
    g=nx.Graph(F)
    v=min(g,key=g.degree.__getitem__)
    if g.degree[v]==1:
        a=next(iter(g[v]))
        return min((1+game(remove(F,{v,a,b})) for b in g[a] if b!=v),default=1000)
    a=min(g[v])
    w=max(g)+1
    split=canon([e for e in F if set(e)!={v,a}]+[(w,a)])
    return min(game(split),min(1+game(remove(F,{v,a,b})) for b in g[v] if b!=a))
if __name__=='__main__':
    c=Counter()
    for g in nx.graph_atlas_g():
        if not g.size() or not nx.is_connected(g): continue
        F=canon(g.edges)
        k=max(nx.core_number(g).values())
        c[k,not any(nx.triangles(g).values()),2*game(F)>=vc(F)]+=1
    print(c)
