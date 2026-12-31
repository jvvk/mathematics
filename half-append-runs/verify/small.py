from bisect import bisect_right
def lengths(N):
    L=3
    D=[1]
    for k in range(N+1):
        D.append((L+1)//2)
        L+=D[-1]
    return D

def greedy(x,D):
    while x:
        i=bisect_right(D,x)-1
        yield i-1
        x-=D[i]

def orbit(N):
    t=1
    for k in range(1,N+1):
        a,t=divmod(3*t,1<<k)
        yield a,t/(1<<k)

if __name__=='__main__':
    N=6000
    D=lengths(N)
    A,X=map(list,zip(*orbit(N)))
    low=1
    for i,x in enumerate(X,1):
        if min(x,1-x)<low:
            low=min(x,1-x)
            print('closest',i,x)
    R=[0]
    mx=0
    prev=-2
    for n,d in enumerate(D[1:]):
        idx=list(greedy(d-1,D))
        j=idx[-1]
        R.append(1+R[j+1])
        if n<20 or j>prev or R[-1]>mx:
            a=set(idx)
            mismatch=next((k for k in range(1,n+2) if (n-k in a)!=A[k-1]),n+2)
            print(n,'j',j,'r',R[-1],'mismatch at index',n-mismatch,'tail',idx[-5:],'x',X[n-j-1])
        prev=max(prev,j)
        mx=max(mx,R[-1])
    from collections import Counter
    print(Counter(R))
