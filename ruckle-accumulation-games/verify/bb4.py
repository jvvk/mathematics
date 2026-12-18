
exec(open('bb3.py').read())
def setup4(n,k):
    order,up,down,Dm,downimm=setup3(n,k)
    M=len(order)
    Um=[0]*M
    for i in range(M):
        m=1<<i
        for q in up[i]: m|=Um[q]
        Um[i]=m
    return order,up,down,Dm,downimm,Um

def search4(n,k,N,H,NODELIM=10**9):
    order,up,down,Dm,downimm,Um=setup4(n,k)
    M=len(order)
    Inc=np.zeros((M,n))
    for i,s in enumerate(order):
        for j in s: Inc[i,j]=1
    full=(1<<M)-1
    stats={'nodes':0,'lp':0,'ambig':0,'pruned_lp':0}
    found=[]
    Hf=float(H)
    pc=lambda v: bin(v).count('1')
    def bits(v):
        while v:
            low=v&-v; yield low.bit_length()-1; v^=low
    def rec(I,A,wit,witmask):
        stats['nodes']+=1
        if stats['nodes']>NODELIM: raise TimeoutError
        # propagate forced
        while True:
            ninc=pc(I); na=pc(A)
            if ninc+na<N: return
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
            if val>=Hf-1e-9 and certify_sorted(n,order,mins,y,mu,H):
                stats['pruned_lp']+=1; return
            if val>=Hf-1e-9: stats['ambig']+=1
            wit=x
            sums=Inc@x
            witmask=0
            for i in np.nonzero(sums>=1-1e-9)[0]: witmask|=1<<int(i)
        if pc(I)>=N:
            found.append(list(bits(I))); return
        if A==0: return
        # if witness covers everything in A that... choose branching element
        best=-1;bq=None
        for i in bits(A):
            u=pc(Um[i]&A); d=pc(Dm[i]&A)
            sc=min(u,d)
            if sc>best: best=sc;bq=i
        q=bq
        # include branch first
        rec(I|(Um[q]&A),A&~Um[q],wit,witmask)
        if found: return
        rec(I,A&~Dm[q],wit,witmask)
    rec(0,full,np.zeros(n),0)
    return order,stats,found
