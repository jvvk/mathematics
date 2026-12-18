
exec(open('bb.py').read())
def setup3(n,k):
    order,up,down=setup(n,k)
    M=len(order)
    Dm=[0]*M
    for i in reversed(range(M)):
        m=1<<i
        for q in down[i]: m|=Dm[q]
        Dm[i]=m
    downimm=[sum(1<<q for q in down[i]) for i in range(M)]
    return order,up,down,Dm,downimm

def tau_sorted(n,order,mins):
    # min sum a st a_i-a_{i+1}>=0, a(S)>=1 S in mins, a>=0
    m=len(mins)
    A=np.zeros((m+n-1,n)); b=np.zeros(m+n-1)
    for r,i in enumerate(mins):
        for j in order[i]: A[r,j]=-1
        b[r]=-1
    for i in range(n-1):
        A[m+i,i]=-1; A[m+i,i+1]=1
    res=linprog(np.ones(n),A_ub=A,b_ub=b,bounds=[(0,None)]*n,method='highs')
    d=-res.ineqlin.marginals
    return res.fun,res.x,d[:m],d[m:]

def certify_sorted(n,order,mins,y,mu,H):
    q=lambda v: Fraction(float(v)).limit_denominator(10**4) if v>1e-12 else Fraction(0)
    yq=[q(v) for v in y]; muq=[q(v) for v in mu]
    col=[Fraction(0)]*n
    for r,i in enumerate(mins):
        if yq[r]:
            for j in order[i]: col[j]+=yq[r]
    for i in range(n-1):
        col[i]+=muq[i]; col[i+1]-=muq[i]
    c=max(col+[Fraction(1)])
    return sum(yq)/c>=H

def search3(n,k,N,H,NODELIM=10**9):
    order,up,down,Dm,downimm=setup3(n,k)
    M=len(order)
    Inc=np.zeros((M,n))
    for i,s in enumerate(order):
        for j in s: Inc[i,j]=1
    full=(1<<M)-1
    stats={'nodes':0,'lp':0,'ambig':0,'pruned_lp':0}
    found=[]
    Hf=float(H)
    sys.setrecursionlimit(100000)
    def rec(p,I,A,wit,witmask):
        stats['nodes']+=1
        if stats['nodes']>NODELIM: raise TimeoutError
        ninc=bin(I).count('1')
        na=bin(A).count('1')
        if ninc+na<N: return
        slack=ninc+na-N
        forced=0
        a=A
        while a:
            low=a&-a; i=low.bit_length()-1; a^=low
            if bin(Dm[i]&A).count('1')>slack: forced|=low
        need=I|forced
        if need & ~witmask:
            mins=[]
            x_=need
            while x_:
                low=x_&-x_; i=low.bit_length()-1; x_^=low
                if downimm[i]&need==0: mins.append(i)
            stats['lp']+=1
            val,x,y,mu=tau_sorted(n,order,mins)
            if val>=Hf-1e-9 and certify_sorted(n,order,mins,y,mu,H):
                stats['pruned_lp']+=1; return
            if val>=Hf-1e-9: stats['ambig']+=1
            wit=x
            sums=Inc@x
            witmask=0
            for i in np.nonzero(sums>=1-1e-9)[0]: witmask|=1<<int(i)
        if ninc>=N:
            found.append([i for i in range(M) if I>>i&1]); return
        if A==0: return
        low=A&-A; q=low.bit_length()-1
        if all(I>>j&1 for j in up[q]):
            rec(q+1,I|low,A^low,wit,witmask)
        if not (forced>>q&1):
            rec(q+1,I,A&~Dm[q],wit,witmask)
    rec(0,0,full,np.zeros(n),0)
    return order,stats,found
