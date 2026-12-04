"""Independent exact tile-grid enumeration and audit; no author modules imported."""
import sys, json
from collections import Counter, defaultdict
from itertools import combinations

def inv(w):
    return sum(a>b for i,a in enumerate(w) for b in w[i+1:])

def transpose(g):
    return tuple(''.join(g[j][i].translate(str.maketrans('|-','-|')) for j in range(len(g))) for i in range(len(g)))

def grids(n, symmetric=True):
    # All alternating rows, independently assembled from odd supports.
    patterns=[]
    for k in range(1,n+1,2):
        for support in combinations(range(n),k):
            row=[0]*n
            for t,j in enumerate(support): row[j]=1 if t%2==0 else -1
            patterns.append(tuple(row))
    rows=[]; col=[0]*n
    def rec():
        i=len(rows)
        if i==n:
            assert col==[1]*n
            out=[]; above=[0]*n
            for row in rows:
                left=0; tiles=''
                for j,v in enumerate(row):
                    tiles += 'r' if v==1 else 'j' if v==-1 else {(0,0):'.',(0,1):'|',(1,0):'-',(1,1):'+'}[left,above[j]]
                    left+=v; above[j]+=v
                out.append(tiles)
            yield tuple(out)
            return
        for row in patterns:
            if symmetric and (row[i]!=0 or any(row[j]!=rows[j][i] for j in range(i))): continue
            if any(not 0<=col[j]+row[j]<=1 for j in range(n)): continue
            rows.append(row)
            for j in range(n): col[j]+=row[j]
            yield from rec()
            for j in range(n): col[j]-=row[j]
            rows.pop()
    yield from rec()

def trace(g):
    n=len(g); visits=defaultdict(list); perm=[]; seen=set(); crossings=0
    for c in range(n):
        i,j,d=n-1,c,'U'
        while j<n:
            assert i>=0, ('top exit',g,c)
            t=g[i][j]
            assert (d=='U' and t in '|+r') or (d=='R' and t in '-+j'), ('bad tile entry',g,c,i,j,d)
            visits[i,j].append((c,d))
            if t=='r': d='R'
            if t=='j': d='U'
            if d=='U': i-=1
            else: j+=1
        perm.append(i+1)
    for i in range(n):
        for j in range(n):
            v=visits[i,j]
            assert len(v)==(2 if g[i][j]=='+' else 0 if g[i][j]=='.' else 1)
            if len(v)==2:
                assert {d for _,d in v}=={'U','R'}
                pair=tuple(sorted(c for c,_ in v)); crossings+=1
                if pair in seen: return tuple(perm),False,visits
                seen.add(pair)
    assert crossings==inv(perm)
    assert sum(r.count('.') for r in g)==crossings
    return tuple(perm),True,visits

def colmove(g,x,y):
    # 0-based grid surgery, using only the two columns and local tile rules.
    n=len(g); assert g[x][y]=='.' and g[x][y+1] in '|r'
    end=next((z for z in range(x+1,n) if g[z][y+1]=='j'),None)
    final=end is None
    if final: end=max(z for z in range(n) if g[z][y]=='r')
    assert end>x
    h=[list(r) for r in g]
    h[x][y]='r'; h[x][y+1]={'|':'j','r':'-'}[g[x][y+1]]
    for z in range(x+1,end):
        left,right=g[z][y:y+2]
        assert right in '|+'
        h[z][y]='+' if left in '-+j' else '|'
        h[z][y+1]=left if left in 'rj' else right if left in '|+' else { '|':'.','+':'-'}[right]
    h[end][y]={'-':'j','r':'|'}[g[end][y]]
    h[end][y+1]='r' if final else '.'
    return tuple(''.join(r) for r in h),end,final

def conj(w,a):
    s=lambda k: a+1 if k==a else a if k==a+1 else k
    v=list(w); v[a-1],v[a]=v[a],v[a-1]
    return tuple(s(k) for k in v)

def protected(runs,W,X):
    p={(z,W[z]) for z in range(X,len(W))}
    p.update((z,c) for lo,hi,c in runs if c>=W[X] for z in range(max(lo,X),hi+1))
    return p

S=Counter(); examples={}
def require(b,label,data=None):
    S[label]+=1
    if not b: raise AssertionError((label,data))

def step(g, previous=None):
    n=len(g); off=[(i,j) for i in range(n) for j in range(n) if i!=j and g[i][j]=='.']
    x0=min(i for i,j in off); x=x0; y=max(j for i,j in off if i==x0)
    records=[]; prior_created=None; original=g
    if previous:
        old,runs,W=previous
        require(y==runs[0][2]-1,'second_start')
    while True:
        slide_from=(x,y); hop=None
        while g[x][y+1]=='.':
            if x==y+1:
                hop=(x,y); x-=1; y+=1
            else: y+=1
        if hop:
            S['hops']+=1
            if records:
                px,pe,py,pf=records[-1]
                S['hop_after_'+('lower' if px>=py+2 else 'overlap' if pe>=py+2 else 'disjoint')]+=1
                if px>=py+2:
                    examples.setdefault('lower_hop',{'n':n,'grid':original,'previous_shift':records[-1],'hop':hop,'current_mark':(x,y)})
                    if previous:
                        examples.setdefault('step2_lower_hop',{'n':n,'Bprime':original,'previous_shift':records[-1],'hop':hop,'current_mark':(x,y),'runs':previous[1],'W':previous[2]})
                if pe!=py+2:
                    S['hop_delayed']+=1
                    examples.setdefault('delayed_hop',{'n':n,'grid':original,'previous_shift':records[-1],'hop':hop,'current_mark':(x,y)})
                    if previous:
                        S['step2_hop_delayed']+=1
                        examples.setdefault('step2_delayed_hop',{'n':n,'Bprime':original,'previous_shift':records[-1],'hop':hop,'current_mark':(x,y),'runs':previous[1],'W':previous[2]})
        if prior_created:
            bx,by=x,y
            while True:
                L=by
                while L>0 and L-1!=bx and g[bx][L-1]=='.': L-=1
                if bx<by and L==bx+1: bx,by=bx+1,bx
                else: break
            require((bx,L)==prior_created,'backward_rule',(g,(x,y),prior_created,(bx,L)))
        if previous:
            require(y<W[x],'A')
            require(all(g[z][c]==old[z][c] for z,c in protected(runs,W,x)),'P')
            if hop:
                hy=hop[1]; require(W[hy]>=hy+2,'hop_bound')
        before=g
        h,end,f=colmove(g,x,y)
        w,red,_=trace(h); require(red,'first_reduced')
        p,_,_=trace(g)
        expected=list(p)
        if f: expected[y],expected[y+1]=expected[y+1],expected[y]
        require(w==tuple(expected),'column_permutation')
        ht=transpose(h); out,end2,f2=colmove(ht,x,y)
        require((end2,f2)==(end,f),'sync')
        require(out==transpose(out),'symmetric')
        g=transpose(out); w2,red,_=trace(g)
        require(red,'second_reduced')
        require(w2==(conj(p,y+1) if f else p),'shift_permutation')
        if previous:
            # The interim no-hop protected set used by F4.
            if not f: require(all(g[z][c]==old[z][c] for z,c in protected(runs,W,end)),'P_before_hop')
        if x<=y<=end or x<=y+1<=end:
            block=''.join(before[i][j] for i in (y,y+1) for j in (y,y+1))
            require(block in ('++++','.|-+'),'overlap_shape')
            S['overlap_'+block]+=1
        if before[end][y]=='r' and not f: S['r_bottom_nonfinal']+=1
        records.append((x,end,y,f))
        if f: return g,(y+1,(x0+2)//2),records
        prior_created=(end,y+1); x,y=end,y+1

def run_structure(g,records):
    n=len(g); runs=[(lo,n-1 if f else hi,c) for lo,hi,c,f in records]
    W=[max((c for lo,hi,c in runs if lo<=z<=hi),default=-1) for z in range(n)]
    first=runs[0][0]
    require(all(W[z]<=W[z+1] for z in range(first,n-1)),'W_monotone')
    for (lo,hi,c),(_,_,_,f) in zip(runs,records):
        require(g[lo][c]=='r' and g[hi][c] in ('|+' if f else 'j|') and all(g[z][c] in '|+' for z in range(lo+1,hi)),'K1',(g,runs))
    return runs,W

def ordinary_fd(n):
    # Definition: restrict a symmetric reduced ordinary pipe dream to i>j.
    cells=[(i,j) for i in range(n) for j in range(i) if i+j+1<n]
    out=defaultdict(set)
    for mask in range(1<<len(cells)):
        D=frozenset(c for b,c in enumerate(cells) if mask>>b&1)
        E=D|{(j,i) for i,j in D}|{(i,i) for i in range(n//2)}
        w=list(range(1,n+1))
        for i,j in sorted(E,key=lambda p:(p[0],-p[1])):
            a=i+j+1; w[a-1],w[a]=w[a],w[a-1]
        if inv(w)==len(E) and all(w[w[i]-1]==i+1 and w[i]!=i+1 for i in range(n)):
            out[tuple(w)].add(D)
    return out

def check(n):
    global S
    S=Counter(); images=defaultdict(set); counts=Counter(); total=0
    for g in grids(n):
        p,red,_=trace(g)
        if not red: continue
        require(all(p[p[i]-1]==i+1 and p[i]!=i+1 for i in range(n)),'fpf')
        counts[p]+=1; total+=1; cur=g; pops=[]; prev=None; xprev=None
        while any(cur[i][j]=='.' for i in range(n) for j in range(n) if i!=j):
            x0=next(i for i in range(n) if any(cur[i][j]=='.' for j in range(n) if i!=j))
            nxt,pop,rec=step(cur,prev if xprev==x0 else None)
            runs,W=run_structure(nxt,rec)
            prev=(nxt,runs,W); xprev=x0; cur=nxt; pops.append(pop)
        require(len(pops)==(inv(p)-n//2)//2,'length')
        require(all(a>=2*r for a,r in pops),'O3')
        require(all(r<=s and (r!=s or a>b) for (a,r),(b,s) in zip(pops,pops[1:])),'O1_O2')
        D=frozenset((a-r,r-1) for a,r in pops)
        require(D not in images[p],'injective'); images[p].add(D)
    fd=ordinary_fd(n)
    require(dict(images)==dict(fd),'FD_set_equality')
    print(json.dumps({'n':n,'BPD':total,'fpf_permutations':len(counts),'FD':sum(map(len,fd.values())),'checks':dict(sorted(S.items()))}),flush=True)

if __name__=='__main__':
    for n in map(int,sys.argv[1:]): check(n)
