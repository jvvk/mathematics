import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify13 import *
# Encode a vector over F3 by disjoint masks of positive and negative entries.
def add(a,b,c,d):
    return ((a&~(c|d))|(c&~(a|b))|(b&d), (b&~(c|d))|(d&~(a|b))|(a&c))
def rank3(k):
    rows={m:1<<i for i,m in enumerate(m for m in M if m.bit_count()==k)}
    piv={}
    for m in M:
        if m.bit_count()!=k+1: continue
        v=[rows[m^x] for x in bits(m)]
        a,b=sum(v[::2]),sum(v[1::2])
        while a|b:
            h=(a|b).bit_length()
            if b.bit_length()==h: a,b=b,a
            if h not in piv:
                piv[h]=a,b
                break
            c,d=piv[h]
            a,b=add(a,b,d,c)
    return len(piv)
print('mod 3',rank3(3),rank3(4))
