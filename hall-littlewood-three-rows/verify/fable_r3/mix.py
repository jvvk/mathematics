# mixed-parameter generalized HL: row i has parameter q=t+1 (flag 1) or t (flag 0).
# M_{a,flags} = h( z^a prod_{i<j} (1-R_ij)/(1-c_i R_ij) ),  expanded in Q'_lambda(t).
import sys, json, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eng import *
def kostant_rows(a, flags):
    """dict vector->poly: sum over root multisets on pairs (i,j), i<j, flags[i]=1, weights w(c)=(t+1)^{c-1}."""
    l=len(a)
    D={tuple(a):(1,)}
    for i in range(l):
        if not flags[i]: continue
        for j in range(i+1,l):
            N={}
            for v,p in D.items():
                # move c units from j to i ; need suffix sums >=0 : prune on suffix sum from j
                c=0
                while True:
                    u=list(v); u[i]+=c; u[j]-=c; u=tuple(u)
                    if sum(u[j:])<0: break
                    dadd(N,u,pmul(p,ppow(T1,c-1) if c>0 else (1,)))
                    c+=1
            D=N
    return D
def mixed(a,flags):
    return lin_straighten(kostant_rows(a,flags))
def load(n):
    d=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/../compute/data/n%02d.json'%n))
    P=[tuple(x) for x in d['partitions']]
    return P,{(P[i],P[j]):tuple(d['b_t1_t'][i][j]) for i in range(len(P)) for j in range(len(P))}
if __name__=='__main__':
    N=int(sys.argv[1])
    # validation: all flags 1 == stored
    mis=0;tot=0
    for n in range(1,min(N,8)+1):
        P,B=load(n)
        for mu in P:
            R=mixed(mu,[1]*len(mu))
            for lam in P:
                tot+=1
                if R.get(lam,())!=B[(lam,mu)]: mis+=1
    print('validation all-q vs stored: entries',tot,'mismatch',mis)
    if mis: sys.exit(1)
    # test all flag patterns on partitions
    from collections import defaultdict
    res=defaultdict(lambda:[0,0,None])
    for n in range(1,N+1):
        for mu in partitions(n):
            l=len(mu)
            for flags in itertools.product([0,1],repeat=l-1):
                flags=flags+(0,)
                R=mixed(mu,flags)
                # classify pattern
                s=''.join(map(str,flags))
                if '1' not in s: continue
                kind='other'
                st=s.rstrip('0')
                if set(st)=={'1'}: kind='A:q-prefix,t-suffix'   # includes all-q
                z=s[:-1]
                if z.lstrip('0') and set(z.lstrip('0'))=={'1'} and z[0]=='0': kind='B:t-prefix,q-suffix'
                r=res[kind]; r[0]+=1
                if neg(R):
                    r[1]+=1
                    if r[2] is None: r[2]=(mu,s,{k:v for k,v in R.items() if any(c<0 for c in v)})
    for k,v in res.items(): print(k,v)
