"""Exclude triangle-free VC-critical graphs with n=11, alpha=4 and min degree 3.
Plain Python, no atlas or solver. Repetitions under relabeling are harmless.
"""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def bits(xs):
    return sum(1<<x for x in xs)

def certify():
    U=range(6)
    pairs=list(combinations(U,2))
    candidates=[bits(a) for k in (2,3) for a in combinations(U,k)]
    four=[bits(a) for a in combinations(U,4)]
    # For each 5-set, precompute the mask of its pairs in the space of all 55 pairs.
    pair_index={p:1<<i for i,p in enumerate(combinations(range(11),2))}
    five=[sum(pair_index[p] for p in combinations(a,2)) for a in combinations(range(11),5)]
    star=sum(pair_index[j,10] for j in range(6,10))
    cross={(j,a):sum(pair_index[i,j] for i in U if a>>i&1)
           for j in range(6,10) for a in candidates}
    count=Counter()
    for m in range(1<<15):
        h=[p for i,p in enumerate(pairs) if m>>i&1]
        adj=[0]*6
        for i,j in h:
            adj[i]|=1<<j
            adj[j]|=1<<i
        if any(adj[i]&adj[j] for i,j in h): continue
        def independent(a):
            return all(not (adj[i]&a) for i in U if a>>i&1)
        if any(map(independent,four)): continue
        count['H']+=1
        choices=list(filter(independent,candidates))
        # An edge from the root 10 to a neighbour j can only be critical if
        # H has an independent triple avoiding the neighbours of j.
        triples=[a for a in choices if a.bit_count()==3]
        choices=[a for a in choices if any(not (a&t) for t in triples)]
        base=star+sum(pair_index[p] for p in h)
        for row in combinations_with_replacement(choices,4):
            if (row[0]|row[1]|row[2]|row[3])!=63: continue  # else N(10) extends
            if any(not 3<=adj[i].bit_count()+sum((a>>i)&1 for a in row)<=4 for i in U): continue
            count['degree']+=1
            edges=base+sum(cross[j,a] for j,a in enumerate(row,6))
            witness=0
            for p in five:
                e=edges&p
                if not e: break  # independent 5-set
                if e.bit_count()==1: witness|=e
            else:
                count['alpha4']+=1
                if witness==edges:
                    count['critical']+=1
                    print('obstruction',h,row)
    print({k:count[k] for k in ['H','degree','alpha4','critical']})
    assert count['critical']==0
    assert (count['H'],count['degree'],count['alpha4'])==(2812,28215,3945), count
if __name__=='__main__': certify()
