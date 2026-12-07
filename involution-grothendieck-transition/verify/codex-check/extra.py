from check import *

def dpoly(poly,d):
    out=defaultdict(int)
    for ex,c in poly.items():
        out[ex]-=c
        a,b=ex[d],ex[d+1]
        for h in range(abs(a-b)):
            ee=list(ex)
            if a>b:ee[d],ee[d+1]=a-1-h,b+h;cc=c
            else:ee[d],ee[d+1]=b-1-h,a+h;cc=-c
            out[tuple(ee)]+=cc
            ee[d]+=1;out[tuple(ee)]+=cc
    return {m:c for m,c in out.items() if c}

def dominant_product(v):
    n=len(v);zero=(0,)*n;out={zero:1}
    diagram={(i,j) for i in range(n) for j in range(n) if j<v[i] and i<v[j]}
    lengths=[sum((i,j) in diagram for j in range(n)) for i in range(n)]
    if any({j for ii,j in diagram if ii==i}!=set(range(lengths[i])) for i in range(n)) or any(a<b for a,b in zip(lengths,lengths[1:])):return None
    for i,j in sorted(diagram):
        if i<j:continue
        nxt=defaultdict(int)
        for ex,c in out.items():
            for sh in ([(i,)] if i==j else [(i,),(j,),(i,j)]):
                ee=list(ex)
                for a in sh:ee[a]+=1
                nxt[tuple(ee)]+=c
        out=dict(nxt)
    return out

def poly_validation(n):
    ps=polynomials(n);checks=defaultdict(int);fail=[]
    for v,p in ps.items():
        dom=dominant_product(v)
        if dom is not None:
            checks['dominant']+=1
            if dom!=p:fail.append(('dominant',v))
        for d in range(n-1):
            if v[d]>v[d+1]:
                checks['divided_difference']+=1
                if dpoly(p,d)!=ps[theta(v,d)]:fail.append(('divided_difference',v,d))
    print(json.dumps({'polynomial_validation_N':n,'tests':dict(checks),'failures':fail}),flush=True)
    FAILED[0]+=len(fail)

def path_checks(n):
    count=0;fail=[];types=defaultdict(int)
    for u in invs(n):
        ds=[d for d in range(n-1) if u[d]<u[d+1] and not(u[d]==d and u[d+1]==d+1)]
        if not ds:continue
        w=u+(n,n+1)
        for j,k in enumerate(u):
            if j>k:continue
            adj=[d for d in ds if {d,d+1}&{j,k}]
            left=[d for d in ds if d<j];right=[d for d in ds if d>k]
            d=adj[0] if adj else max(left) if left else min(right) if right else ds[0]
            v=theta(w,d)
            jj,kk=sorted(d+1 if q==d else d if q==d+1 else q for q in (j,k))
            typ='adjacent' if adj else 'A'
            if not adj:
                mixed=[]
                for side in '-+':
                    gs={g for i in (range(jj) if side=='-' else range(kk+1,n+2)) if rank(g:=tau(v,i,jj) if side=='-' else tau(v,kk,i))==rank(v)+1}
                    nd=sum(g[d]>g[d+1] for g in gs)
                    if nd<len(gs):mixed.append((len(gs),nd))
                if mixed:
                    if mixed==[(2,1)]:typ='C'
                    elif len(fail)<5:fail.append((u,j,k,d,mixed))
            types[typ]+=1;count+=1
    print(json.dumps({'path_n':n,'padding':2,'marks':count,'types':dict(types),'failures':fail}),flush=True)
    FAILED[0]+=len(fail)

def extra_rank(n):
    D=Data(n);stats=defaultdict(int);fail=[];core_rows=set()
    for vi,v in enumerate(D.vs):
        for j,k in D.marks(v):
            gs=D.gens(vi,j,k,'-');rg=D.region(vi,gs);ks=D.K(vi,j,k,'-')
            if k<n-2 and v[-2:]==(n-2,n-1):
                for side in '-+':
                    kk=D.K(vi,j,k,side);stats['stability']+=1
                    if any(D.vs[x][-1]!=n-1 for x in kk):fail.append(('stability',v,j,k,side))
            for d in range(n-1):
                if {d,d+1}&{j,k} or v[d]<=v[d+1] or v[d]==d+1:continue
                hs={g for g in gs if D.vs[g][d]>D.vs[g][d+1]}
                if len(hs)!=1 or len(gs)==1:continue
                face={x for x in ks if D.vs[x][d+1]<v[d]};kh=D.Kregion(vi,D.region(vi,hs));stats['one_desc_face']+=1
                if face!=kh:fail.append(('one_desc_face',v,j,k,d))
                ac=[i for i in range(j) if v[i]<k and not any(v[i]<v[s]<k for s in range(i+1,j))]
                E=sorted(set(ac)|{v[i] for i in ac}|{j,k});cv=tuple(E.index(v[a])+1 for a in E)
                core_rows.add((''.join(map(str,cv)),E.index(j)+1,E.index(d)+1))
    print(json.dumps({'extra_rank_N':n,'tests':dict(stats),'core_rows':sorted(core_rows),'failures':fail}),flush=True)
    FAILED[0]+=len(fail)

if __name__=='__main__':
    for n in range(2,9):poly_validation(n)
    for n in range(2,11):path_checks(n)
    extra_rank(9)
    sys.exit(1 if FAILED[0] else 0)
