"""Condition on one agent's ranking and average over the ranks deleted by others.
This test uses neither state factors nor the suffix formula in check.py.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

@lru_cache(None)
def player(order, scores):
    if not scores:
        return F(0)
    if order[0]:
        return scores[-1] + player(order[1:], scores[:-1])
    # Other agents' rankings are exchangeable on the surviving item labels.
    return sum(player(order[1:],scores[:j]+scores[j+1:]) for j in range(len(scores))) / len(scores)

def value(w, agents):
    return sum(player(tuple(c==a for c in w),tuple(range(1,len(w)+1))) for a in agents)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    a, b = (value(w,'ABC') for w in ['ABCABC','ABCCBA'])
    assert a == F(1288,45) and b == F(2567,90) and a-b == F(1,10)
    print(f'ABCABC {a}, ABCCBA {b}, difference {a-b}')
    count = 0
    for n in range(1,5):
        for m in range(9):
            agents=range(n)
            best=value(tuple(j%n for j in range(m)), agents)
            for w in product(agents,repeat=m):
                x=value(w,agents)
                cyclic=(len(set(w[:n]))==min(n,m) and w[n:]==w[:max(m-n,0)])
                assert x<=best and (x==best)==cyclic, (w,x,best)
                count+=1
    print(count,'policies checked by random deletion')
