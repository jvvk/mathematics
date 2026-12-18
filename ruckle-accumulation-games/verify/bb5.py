
exec(open('bb4.py').read())
def make_cert(n,order,mins,y,mu,H):
    q=lambda v: Fraction(float(v)).limit_denominator(10**4) if v>1e-12 else Fraction(0)
    yq=[q(v) for v in y]; muq=[q(v) for v in mu]
    col=[Fraction(0)]*n
    for r,i in enumerate(mins):
        if yq[r]:
            for j in order[i]: col[j]+=yq[r]
    for i in range(n-1):
        col[i]+=muq[i]; col[i+1]-=muq[i]
    c=max(col+[Fraction(1)])
    yq=[v/c for v in yq]; muq=[v/c for v in muq]
    if sum(yq)>=H:
        return ({order[mins[r]]:yq[r] for r in range(len(mins)) if yq[r]}, muq)
    return None

def search5(n,k,N,H,NODELIM=10**9):
    order,up,down,Dm,downimm,Um=setup4(n,k)
    M=len(order)
    Inc=np.zeros((M,n))
    for i,s in enumerate(order):
        for j in s: Inc[i,j]=1
    full=(1<<M)-1
    stats={'nodes':0,'lp':0,'ambig':0,'pruned_lp':0}
    found=[]; tree=[]
    Hf=float(H)
    pc=lambda v: bin(v).count('1')
    def bits(v):
        while v:
            low=v&-v; yield low.bit_length()-1; v^=low
    def rec(I,A,wit,witmask):
        stats['nodes']+=1
        if stats['nodes']>NODELIM: raise TimeoutError
        while True:
            ninc=pc(I); na=pc(A)
            if ninc+na<N:
                tree.append(('C',)); return
            slack=ninc+na-N
            forced=0
            for i in bits(A):
                if pc(Dm[i]&A)>slack: forced|=1<<i
            if not forced: break
            I|=forced; A&=~forced
        if I & ~witmask:
            mins=[i for i in bits(I) if downimm[i]&I==0]
            stats['lp']+=1
            val,x,y,mu=tau_sorted(n,order,mins)
            if val>=Hf-1e-9:
                cert=make_cert(n,order,mins,y,mu,H)
                if cert is not None:
                    stats['pruned_lp']+=1; tree.append(('L',cert)); return
                stats['ambig']+=1
            wit=x
            sums=Inc@x
            witmask=0
            for i in np.nonzero(sums>=1-1e-9)[0]: witmask|=1<<int(i)
        if pc(I)>=N:
            found.append(list(bits(I))); tree.append(('F',)); return
        if A==0:
            tree.append(('C',)); return
        best=-1;bq=None
        for i in bits(A):
            u=pc(Um[i]&A); d=pc(Dm[i]&A)
            sc=min(u,d)
            if sc>best: best=sc;bq=i
        q=bq
        tree.append(('B',order[q]))
        rec(I|(Um[q]&A),A&~Um[q],wit,witmask)
        if found: return
        rec(I,A&~Dm[q],wit,witmask)
    rec(0,full,np.zeros(n),0)
    return order,stats,found,tree
