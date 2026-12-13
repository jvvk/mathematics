import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations
from check import *
def numbers(g,limit=6):
    f=canon(g.edges)
    prev={():0}
    old=0
    for k in range(1,limit+1):
        piv={}
        now={}
        for t in prev:
            free=set(g).difference(*t)
            for e in f:
                if t and e<=t[-1] or not free.issuperset(e): continue
                u=t+(e,)
                now[u]=len(now)
                b=sum(1<<prev[p] for p in combinations(u,k-1))
                while b:
                    h=b.bit_length()
                    if h not in piv:
                        piv[h]=b
                        break
                    b^=piv[h]
        yield len(prev),len(prev)-old-len(piv)
        old=len(piv)
        prev=now
        if not prev: break
if __name__=='__main__':
    for g in [nx.complete_graph(4),nx.cycle_graph(5),nx.circulant_graph(13,[1,5]),nx.circulant_graph(17,[1,4])]:
        print(len(g),vc(canon(g.edges)),list(numbers(g,6)),flush=True)
