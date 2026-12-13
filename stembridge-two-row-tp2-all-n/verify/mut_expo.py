"""Independent audit (Claude, 2026-12-12) of Codex R5a's charging proof of Conjecture C.
Own code, no Codex files. Checks, for every two-row (a,b), a>b>=2, n<=N:
 L1  every marked n-cycle has a first crossing c<n and R_0..R_{c-1} is feasible for W_sigma;
 MAP the switch at m sends (sigma,i,m) to a target whose reconstruction at m returns (sigma,i) (bijection onto
     (target, eligible m)); every (target, m) with m eligible arises;
 L2  for each target: target order constant through each eligible m; crossing target step only at the last eligible m;
     nesting of reconstructed rectangles; feasibility of (R_m,T_m) in case 1 and R_m in case 2 for W_tau;
 WT  W_sigma = W_tau / P(T_m) (case 1) or W_tau * P(T_m) (case 2);
 SUM sum_targets W - sum_sources W equals G = F(A(q))/norm at random rational q (exact Fractions).
Labels 1..n; cuts (k,l), 1<=k,l<=n-1; A(q)_ij = prod_{k<i,l<j} (1+q_kl).
"""
import itertools, random, sys
# 2026-12-13 after Codex referee: explicit Lemma 5.1 (RECON) and sandwich (6) checks, fixed seeds,
# hooks via argv[2]=1, nonzero exit status on any failure.
from fractions import Fraction
from collections import Counter

def cycles_of(p):
    n=len(p); seen=[False]*n; out=[]
    for s in range(n):
        if not seen[s]:
            c=[]; x=s
            while not seen[x]: seen[x]=True; c.append(x); x=p[x]
            out.append(c)
    return out

def expo(p, n):  # exponent min(N,S) at each cut, labels 0..n-1 -> label = idx+1
    e={}
    for k in range(1,n):
        for l in range(1,n):
            N=sum(1 for i in range(n) if i+1<=k and p[i]+1<=l)
            S=sum(1 for i in range(n) if i+1>k and p[i]+1>l)
            e[(k,l)]=min(N,S)+(1 if (k,l)==(1,1) else 0)
    return e

def rect(t1,t2,h1,h2):  # labels 1-based; cuts [min,max) x [min,max)
    return frozenset((k,l) for k in range(min(t1,t2),max(t1,t2)) for l in range(min(h1,h2),max(h1,h2)))

def lab(x): return x+1

def feasible(rects, e):
    c=Counter()
    for R in rects: c.update(R)
    return all(c[z]<=e[z] for z in c)

def run(a,b):
    n=a+b; fails=Counter(); pairs=set()
    perms=list(itertools.permutations(range(n)))
    E={p:expo(p,n) for p in perms}
    # sources
    for p in perms:
        if len(cycles_of(p))!=1: continue
        for i in range(n):
            X=[None]*(n+1); Y=[None]*(n+1)
            x=i
            for t in range(n+1): X[t]=x; x=p[x]
            y=i
            for _ in range(b): y=p[y]
            for t in range(n+1): Y[t]=y; y=p[y]
            def par(t): return (X[t]<Y[t])==(X[t+1]<Y[t+1])
            c=next((t for t in range(n) if not par(t)), None)
            if c is None: fails['nocross']+=1; continue
            Rs=[rect(lab(X[t]),lab(Y[t]),lab(X[t+1]),lab(Y[t+1])) for t in range(c)]
            if not feasible(Rs,E[p]): fails['L1']+=1
            for m in range(c+1):
                q=list(p); q[X[m]],q[Y[m]]=p[Y[m]],p[X[m]]; q=tuple(q)
                cyc=cycles_of(q); lens=sorted(len(z) for z in cyc)
                if lens!=sorted([a,b]): fails['split']+=1; continue
                inv=[0]*n
                for u,v in enumerate(q): inv[v]=u
                u=X[m]; v=Y[m]
                for _ in range(m): u=inv[u]; v=inv[v]
                ca=next(z for z in cyc if X[m] in z)
                if len(ca)!=a: fails['acycle']+=1
                pairs.add((q,u,v,m,p,i))
    # targets
    got={}
    for (q,u,v,m,p,i) in pairs: got[(q,u,v,m)]=(p,i)
    ntarget=0; nelig=0
    for q in perms:
        cyc=cycles_of(q)
        if sorted(len(z) for z in cyc)!=sorted([a,b]): continue
        A=next(z for z in cyc if len(z)==a); B=next(z for z in cyc if len(z)==b)
        for u0 in A:
            for v0 in B:
                ntarget+=1
                U=[u0]; V=[v0]
                for _ in range(n): U.append(q[U[-1]]); V.append(q[V[-1]])
                elig=[]
                for m in range(n):
                    s=list(q); s[U[m]],s[V[m]]=q[V[m]],q[U[m]]; s=tuple(s)
                    inv=[0]*n
                    for x,y in enumerate(s): inv[y]=x
                    Xs=[None]*(m+2); Ys=[None]*(m+2)
                    Xs[m]=U[m]; Ys[m]=V[m]
                    for t in range(m-1,-1,-1): Xs[t]=inv[Xs[t+1]]; Ys[t]=inv[Ys[t+1]]
                    Xs[m+1]=s[U[m]]; Ys[m+1]=s[V[m]]
                    for t in range(m+1):  # Lemma 5.1 at every m<n, before the eligibility filter
                        xf=U[t] if m-t<a else V[t+a]
                        yf=V[t] if m-t<b else U[t+b]
                        if Xs[t]!=xf or Ys[t]!=yf: fails['RECON']+=1
                    if any((Xs[t]<Ys[t])!=(Xs[t+1]<Ys[t+1]) for t in range(m)): continue
                    elig.append((m,s,Xs,Ys))
                    if (q,u0,v0,m) not in got: fails['MAPmissing']+=1
                    elif got[(q,u0,v0,m)]!=(s,Xs[0]): fails['MAPmismatch']+=1
                nelig+=len(elig)
                prev=None
                for idx,(m,s,Xs,Ys) in enumerate(elig):
                    for t in range(m+1):
                        if U[m]<V[m]: ok=U[t]<=Xs[t]<Ys[t]<=V[t]
                        else: ok=V[t]<=Ys[t]<Xs[t]<=U[t]
                        if not ok: fails['SANDWICH']+=1
                    if any((U[t]<V[t])!=(U[m]<V[m]) for t in range(m+1)): fails['L2order']+=1
                    T=rect(lab(U[m]),lab(V[m]),lab(U[m+1]),lab(V[m+1]))
                    tpar=(U[m]<V[m])==(U[m+1]<V[m+1])
                    Rm=[rect(lab(Xs[t]),lab(Ys[t]),lab(Xs[t+1]),lab(Ys[t+1])) for t in range(m)]
                    eq,es=E[q],E[s]
                    if tpar:
                        if any(es[z]!=eq[z]-(z in T) for z in eq): fails['WT1']+=1
                        if not feasible(Rm+[T],eq): fails['F1']+=1
                    else:
                        if idx!=len(elig)-1: fails['crossnotlast']+=1
                        if any(es[z]!=eq[z]+(z in T) for z in eq): fails['WT2']+=1
                        if not feasible(Rm,eq): fails['F2']+=1
                    if prev is not None:
                        pRm,pT=prev
                        old=pRm+[pT]
                        if any(not (Rm[t]<=old[t]) for t in range(len(old))): fails['nest']+=1
                    prev=(Rm,T)
    if nelig!=len(pairs): fails['count']+=1
    # SUM identity vs direct immanant at random rational q
    cuts=[(k,l) for k in range(1,n) for l in range(1,n)]
    random.seed(1000*a+b)
    for trial in range(3):
        qv={z:Fraction(random.randint(0,5),random.randint(1,4)) for z in cuts}
        x={z:1+qv[z] for z in cuts}
        def mono(e):
            r=Fraction(1)
            for z,k in e.items(): r*=x[z]**k
            return r
        Am=[[Fraction(1)]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for (k,l) in cuts:
                    if k<i+1 and l<j+1: Am[i][j]*=x[(k,l)]
        F=Fraction(0)
        for p in perms:
            ls=sorted(len(z) for z in cycles_of(p))
            w=Fraction(1)
            for i2 in range(n): w*=Am[i2][p[i2]]
            if ls==sorted([a,b]): F+=a*b*w
            elif ls==[n]: F-=n*w
        norm=Fraction(1)
        for (k,l) in cuts: norm*=x[(k,l)]**max(0,n-k-l)
        tot=Fraction(0)
        for p in perms:
            ls=sorted(len(z) for z in cycles_of(p))
            if ls==sorted([a,b]): tot+=a*b*mono(E[p])
            elif ls==[n]: tot-=n*mono(E[p])
        if tot!=F/norm: fails['SUM']+=1
    return ntarget,len(pairs),dict(fails)

N=int(sys.argv[1]) if len(sys.argv)>1 else 7
BMIN=int(sys.argv[2]) if len(sys.argv)>2 else 2
assert BMIN in (1,2) and N>=5, 'usage: audit.py N>=5 [BMIN in {1,2}]'
bad=0; tested=0
for n in range(3 if BMIN==1 else 5,N+1):
    for b in range(BMIN,n):
        a=n-b
        if a<=b: continue
        r=run(a,b); print((a,b),*r,flush=True)
        tested+=1
        if r[2]: bad+=1
if tested==0: print('NO SHAPES TESTED'); sys.exit(4)
print('FAILED' if bad else 'ALL PASS', bad)
sys.exit(3 if bad else 0)
