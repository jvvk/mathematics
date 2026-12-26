from probes import bounds
import sys
pass
from zt import *
def trees(n):
    L=list(range(n))
    while True:
        yield L
        p=n-1
        while p>0 and L[p]==1: p-=1
        if p==0:return
        q=p-1
        while L[q]!=L[p]-1:q-=1
        L=L[:]
        for i in range(p,n):L[i]=L[i-p+q]
def build(L):
    stack=[]
    for l in L+[-1]:
        while stack and stack[-1][0]>=l:
            a,ch=stack.pop()
            t=root(ch)
            if not stack:return t
            stack[-1][1].append(t)
        stack.append((l,[]))
def check(t,id):
    z=Z(t)[::-1]
    l,h=bounds(z)
    if l>h: print('bad',id,l,h, flush=True)
    return l,h
if __name__=='__main__':
    for n in range(2,14):
        print(n, max(check(build(seq),seq)[0] for seq in trees(n)))
    for br in [[d,2,1] for d in [20,50,100,200]]+[[d,100,3] for d in [1,2,4,8]]+[[d,100,1] for d in [1,2,4,8]]+[[d,20,10] for d in [1,2,4,8]]:
        print(br,check(sym(br),br))
