"""Independent exact checker: raw game forms + recursive order, no canonical reduction."""
from functools import cache
from itertools import product
import json, random, time
forms=[((),())]
keys={((),()):0}
reps=[0]
@cache
def le(a,b):
    return not any(le(b,x) for x in forms[a][0]) and not any(le(y,a) for y in forms[b][1])
def game(L=(),R=()):
    key=(tuple(sorted(set(L))),tuple(sorted(set(R))))
    if key in keys:return keys[key]
    g=len(forms);forms.append(key)
    for h in reps:
        if le(g,h) and le(h,g):keys[key]=h;return h
    keys[key]=g;reps.append(g);return g
@cache
def val(N,B):
    n=len(N)
    if not n:return 0
    L=[];R=[]
    for v in range(n):
        keep=[w for w in range(n) if not (N[v]>>w&1)]
        M=tuple(sum(((N[w]>>z)&1)<<i for i,z in enumerate(keep)) for w in keep)
        C=sum(((B>>z)&1)<<i for i,z in enumerate(keep))
        (L if B>>v&1 else R).append(val(M,C))
    return game(L,R)
def conn(N,strong=False):
    n=len(N)
    if not n:return False
    for start in (range(n) if strong else [0]):
        seen=1<<start
        while True:
            nxt=seen
            for v in range(n):
                if seen>>v&1:
                    nxt|=N[v]
                    if not strong:
                        nxt|=sum(1<<w for w in range(n) if N[w]>>v&1)
            if nxt==seen:break
            seen=nxt
        if seen!=(1<<n)-1:return False
    return True
def hub(N,B,blue=True):
    n=len(N);return tuple(x|1<<n for x in N)+((1<<(n+1))-1,),B|(int(blue)<<n)
def show_graph(N,B):
    return {'blue':[v for v in range(len(N)) if B>>v&1], 'arcs':[(v,w) for v in range(len(N)) for w in range(len(N)) if v!=w and N[v]>>w&1]}
def main():
    f={0:0};fc={};fs={};hubcount=0
    for n in range(1,5):
        distinct=set();zero=[0,0];total=0;weak=0;strong=0
        pairs=[(u,v) for u in range(n) for v in range(n) if u!=v]
        for bits in range(1<<len(pairs)):
            N=[1<<v for v in range(n)]
            for i,(u,v) in enumerate(pairs):N[u]|=((bits>>i)&1)<<v
            N=tuple(N);c=conn(N);s=conn(N,True)
            for B in range(1<<n):
                total+=1;g=val(N,B);distinct.add(g);f.setdefault(g,n)
                if c:weak+=1;fc.setdefault(g,n)
                if s:strong+=1;fs.setdefault(g,n)
                if g==0:zero[0]+=c;zero[1]+=s
                if n<=3:
                    if not le(g,0):
                        H,C=hub(N,B);assert val(H,C)==g;hubcount+=1
                    if not le(0,g):
                        H,C=hub(N,B,False);assert val(H,C)==g;hubcount+=1
        print(f'n={n} positions={total} weak={weak} strong={strong} distinct={len(distinct)} cumulative={len(f)} zero_weak={zero[0]} zero_strong={zero[1]}',flush=True)
    print('hub_exhaustive_both_colours_n<=3:',hubcount,'passed')
    nd=sum(fc.get(g)!=size for g,size in f.items() if g);print('nonzero_fc_discrepancies:',nd);assert nd==0
    print('zero_minima:',f[0],fc[0],fs[0]);assert (fc[0],fs[0])==(3,4)
    N=(5,10,13,14);B=3
    g=val(N,B);print('four_vertex_example:',show_graph(N,B),'value_zero=',g==0,'strong=',conn(N,True));assert g==0 and conn(N,True)
    N=(3,2,5);B=3
    print('three_vertex_example:',show_graph(N,B),'value_zero=',val(N,B)==0,'weak=',conn(N),'strong=',conn(N,True));assert val(N,B)==0 and conn(N)
    rng=random.Random(20261130);counts=[0,0]
    for _ in range(10000):
        n=rng.randrange(1,9);N=tuple((1<<v)|sum((rng.randrange(2)<<w) for w in range(n) if w!=v) for v in range(n));B=rng.randrange(1<<n);g=val(N,B)
        for colour,ok in [(True,not le(g,0)),(False,not le(0,g))]:
            if ok:
                H,C=hub(N,B,colour);assert val(H,C)==g;counts[not colour]+=1
    print('random_hubs_seed_20261130_n1to8:',counts,'passed',flush=True)
    print('boundary_no_hypothesis: red_singleton + blue_hub gives star:',val(*hub((1,),0))==game((0,),(0,)))
    # Export four-vertex values to compare author code independently.
    import cgt
    translation={}
    # Every raw representative is translated recursively, then semantic equivalence checked.
    @cache
    def author(g):
        L,R=forms[g];return cgt.canon(frozenset(author(x) for x in L),frozenset(author(x) for x in R))
    lines=[]
    for g,size in f.items():
        lines.append((cgt.show(author(g)),0 if g==0 else size,fc[g],fs.get(g)))  # zero: the empty position has f=0
    observed={}
    import re
    for line in open('sizes4.txt'):
        m=re.match(r'(.*?)\s+f=(\d+) f_c=(\d+) f_sc=(>4|\d+)',line)
        if m:observed[m[1].strip()]=(int(m[2]),int(m[3]),None if m[4]=='>4' else int(m[4]))
    bad=[(name,(a,b,c),observed.get(name)) for name,a,b,c in lines if observed.get(name)!=(a,b,c)]
    print('sizes4_comparison:',len(lines),'entries; discrepancies=',bad,flush=True)
    assert not bad, bad
    print('forms=',len(forms),'equivalence_classes=',len(reps),flush=True)
if __name__=='__main__':main()
