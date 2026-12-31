"""Distance from 012012... to a path colouring missing a colour on one parity.
BFS uses the three remaining colours with the two extra vertices fixed.
An independent DP minimizes the amount of height change over possible exits.
"""
from collections import deque
if not __debug__: raise RuntimeError("Run without -O")  # release edit (Claude, 2026-12-31)
def bfs(n):
    start=tuple(i%3 for i in range(n))
    q=deque([(start,0)])
    seen={start}
    while q:
        x,d=q.popleft()
        if any(len(set(x[j::2]))<3 for j in (0,1)):
            return d
        for i in range(n):
            for c in range(3):
                if c==x[i] or i>0 and c==x[i-1] or i+1<n and c==x[i+1]:
                    continue
                y=x[:i]+(c,)+x[i+1:]
                if y not in seen:
                    seen.add(y)
                    q.append((y,d+1))
def dp(n):
    best=float('inf')
    for parity in range(2):
        for missing in range(3):
            # A lift can be translated by multiples of 6. If h0 is outside
            # [-2n,2n], translating it toward 0 by 6 cannot increase cost (n>=2).
            D={h:abs(h) for h in range(-2*n,2*n+1,2) if parity or h%3!=missing}
            for i in range(1,n):
                E={}
                for h,cost in D.items():
                    for x in (h-1,h+1):
                        if i%2==parity and x%3==missing:continue
                        E[x]=min(E.get(x,float('inf')),cost+abs(x-i))
                D=E
            best=min(best,min(D.values()))
    assert best%2==0
    return best//2
def witness(m):
    n=2*m
    g=list(range(n))
    for t in range(1,m):
        g[m-1-t]=m-3+t%2
        g[m+t]=m+t%2
    assert len({v%3 for v in g[m%2::2]})<3
    h=list(range(n))
    steps=0
    while h!=g:
        above=[i for i in range(n) if h[i]>g[i]]
        if above:
            i=max(above,key=h.__getitem__)
            h[i]-=2
        else:
            i=min((i for i in range(n) if h[i]<g[i]), key=h.__getitem__)
            h[i]+=2
        assert all(abs(h[i]-h[j])==1 for j in (i-1,i+1) if 0<=j<n)
        steps+=1
    return steps

if __name__=='__main__':
    print('m   path    BFS   min_L1/2     paired_bound    rad3_upper')
    for m in [*range(1,9),9,10,11,12,13,14,15,16,20,32,64]:
        n=2*m
        d=dp(n)
        b=bfs(n) if n<=16 else '-'
        assert d==(m-1)*(m-2)//2==witness(m)
        assert b=='-' or d==b
        print(f'{m:2}  {n:4}  {str(b):>5}    {d:6}        {(m-1)*(m-2)//2:6}           {3*(m+1):4}',flush=True)
