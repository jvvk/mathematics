from functools import lru_cache
from collections import defaultdict
import argparse, json, sys, time

FAILED=[0]  # failures seen by any check in this run; the scripts exit 1 if nonzero

def invs(n):
    a=list(range(n))
    def rec(left):
        if not left:
            yield tuple(a); return
        i=left[0]
        yield from rec(left[1:])
        for j in left[1:]:
            a[i],a[j]=j,i
            yield from rec([v for v in left[1:] if v!=j])
            a[i],a[j]=i,j
    return list(rec(list(range(n))))

def rank(v):
    return (sum(v[i]>v[j] for i in range(len(v)) for j in range(i+1,len(v)))+sum(i<v[i] for i in range(len(v))))//2

def cuts(v):
    n=len(v); return tuple(sum(v[s]>=q for s in range(p)) for p in range(1,n) for q in range(1,n))

def diff(c,b):
    mask=0
    for i,(x,y) in enumerate(zip(c,b)):
        if x<y:return None
        if x>y:mask |= 1<<i
    return mask

def theta(v,d):
    e=d+1; a=list(v)
    if {v[d],v[e]}=={d,e}:
        a[d],a[e]=a[e],a[d]
    else:
        a[d],a[e]=a[e],a[d]
        a=[e if x==d else d if x==e else x for x in a]
    return tuple(a)

def tau(v,i,j):
    pts=sorted({i,j,v[i],v[j]}); m=len(pts); local=tuple(pts.index(v[p])+1 for p in pts); ij=(pts.index(i)+1,pts.index(j)+1)
    new=None
    if local==(1,2):new=(2,1)
    elif local==(2,1,3) and ij in ((2,3),(1,3)):new=(3,2,1)
    elif local==(1,3,2) and ij in ((1,2),(1,3)):new=(3,2,1)
    elif local==(2,1,4,3):
        if ij==(2,3):new=(3,4,1,2)
        elif ij in ((1,3),(2,4),(1,4)):new=(4,2,3,1)
    elif local==(3,4,1,2) and ij in ((1,2),(3,4),(1,4)):new=(4,3,2,1)
    if new is None:return v
    a=list(v)
    for p,x in zip(pts,new):a[p]=pts[x-1]
    return tuple(a)

class Data:
    def __init__(self,n):
        self.n=n; self.vs=invs(n); self.idx={v:i for i,v in enumerate(self.vs)}; self.rs=list(map(rank,self.vs)); self.cs=list(map(cuts,self.vs))
        self.up=[]
        for c in self.cs:
            self.up.append({i:b for i,d in enumerate(self.cs) if (b:=diff(d,c)) is not None})
        self.cache={}
    def marks(self,v):return [(j,k) for j,k in enumerate(v) if j<=k]
    def gens(self,vi,j,k,side):
        r=self.rs[vi]
        return {i for i in self.up[vi] if self.rs[i]==r+1 and (self.vs[i][k]<j if side=='-' else self.vs[i][j]>k)}
    def region(self,vi,g):
        out=0
        for i in g:out |= self.up[vi][i]
        return out
    def Kregion(self,vi,r):return {i for i,b in self.up[vi].items() if b & ~r==0}
    def K(self,vi,j,k,side):
        key=(vi,j,k,side)
        if key not in self.cache:self.cache[key]=self.Kregion(vi,self.region(vi,self.gens(vi,j,k,side)))
        return self.cache[key]

def polynomials(n):
    # Staircase word: row i has s_(n-1),...,s_i, each carrying x_i.
    # Record x-exponents; beta-exponent is degree(x)-involution_rank.
    zero=(0,)*n; unit=tuple(range(n)); dp={unit:{zero:1}}
    for row in range(n-1):
        for d in range(n-2,row-1,-1):
            nxt={v:p.copy() for v,p in dp.items()}
            for v,p in dp.items():
                z=theta(v,d) if v[d]<v[d+1] else v
                dest=nxt.setdefault(z,{})
                for ex,c in p.items():
                    ee=list(ex);ee[row]+=1;ee=tuple(ee)
                    dest[ee]=dest.get(ee,0)+c
            dp=nxt
    return dp

def sumpoly(data,polys,ks):
    out={}
    for vi in ks:
        for m,c in polys[data.vs[vi]].items():out[m]=out.get(m,0)+c
    return out

def factor(poly,j,k):
    out=poly.copy()
    shifts=[(j,)] if j==k else [(j,),(k,),(j,k)]
    for sh in shifts:
        for m,c in poly.items():
            a=list(m)
            for q in sh:a[q]+=1
            a=tuple(a);out[a]=out.get(a,0)+c
    return out

def check(n,poly=False):
    start=time.time();D=Data(n); stats=defaultdict(int); failures=[]
    def ck(name,condition,detail):
        stats[name]+=1
        if not condition and len(failures)<30:failures.append((name,detail))
    polys=polynomials(n) if poly else None
    for vi,v in enumerate(D.vs):
        r=D.rs[vi]
        for j,k in D.marks(v):
            for side in '-+':
                gs=D.gens(vi,j,k,side)
                ts={D.idx[g] for a in (range(j) if side=='-' else range(k+1,n)) if rank(g:=tau(v,a,j) if side=='-' else tau(v,k,a))==r+1}
                ck('tau_vs_intrinsic',gs==ts,(v,j,k,side,gs,ts))
                if side=='-':
                    active=[i for i in range(j) if v[i]<k and not any(v[i]<v[s]<k for s in range(i+1,j))]
                    fs={D.idx[tau(v,i,j)] for i in active}
                    ck('free_rise',fs==gs,(v,j,k))
                ks=D.K(vi,j,k,side)
                if len(gs)==1:ck('one_generator',ks==gs|{vi},(v,j,k,side))
                if side=='-':
                    R=D.region(vi,gs)
                    for p in {j,k}:
                        for t in range(v[p]): # 0-based value >t corresponds 1<=t_real<v_real
                            hs={g for g in gs if D.vs[g][p]>t}
                            kh=D.Kregion(vi,D.region(vi,hs))
                            face={x for x in ks if D.vs[x][p]>t}
                            ck('threshold_face',face<=kh,(v,j,k,p,t,face-kh))
                for d in range(n-1):
                    if v[d]<v[d+1] or (j,k)==(d,d+1):continue
                    w=theta(v,d);wi=D.idx[w];jj,kk=sorted((d+1 if q==d else d if q==d+1 else q for q in (j,k)))
                    kw=D.K(wi,jj,kk,side)
                    desc={x for x in ks if D.vs[x][d]>D.vs[x][d+1]}
                    th=lambda x:D.idx[theta(D.vs[x],d)]
                    use_db=(d in {j,k} and side=='-') or (d+1 in {j,k} and side=='+')
                    if use_db:ok=desc|{th(x) for x in desc}==kw
                    else:ok=all(th(x) in ks for x in ks-desc) and {th(x) for x in desc if th(x) not in ks}==kw
                    ck('transport_all',ok,(v,j,k,d,side))
                    if d in {j,k} and side=='-' and v[d]!=d+1:
                        hs=gs & {x for x in range(len(D.vs)) if D.vs[x][d]>D.vs[x][d+1]}
                        J=D.up[wi][vi];RH=D.region(vi,hs);RW=D.region(wi,D.gens(wi,jj,kk,side))
                        ck('region_identity',RW==RH|J,(v,j,k,d))
                        ck('b1',D.Kregion(vi,RH|J)==D.Kregion(vi,RH),(v,j,k,d))
            if poly and v[-1]==n-1 and k<n-1:
                a=factor(sumpoly(D,polys,D.K(vi,j,k,'-')),j,k);b=sumpoly(D,polys,D.K(vi,j,k,'+'))
                ck('exact_polynomial',a==b,(v,j,k))
    print(json.dumps({'ambient_N':n,'involutions':len(D.vs),'tests':dict(stats),'failures':failures,'seconds':round(time.time()-start,3)},default=list),flush=True)
    FAILED[0]+=len(failures)
    return D

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max',type=int,default=7);ap.add_argument('--poly',type=int,default=7);args=ap.parse_args()
    for n in range(2,args.max+1):check(n,n<=args.poly)
    sys.exit(1 if FAILED[0] else 0)
