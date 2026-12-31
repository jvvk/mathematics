import networkx as nx
from collections import Counter
def feasible(G, k, arcs):
    F=G.to_directed() if arcs else G
    H=nx.line_graph(F)
    if arcs:
        H=H.to_undirected()
        for u,v in G.edges():
            H.remove_edge((u,v),(v,u))
        for v in G:
            import itertools
            H.add_edges_from(itertools.combinations(F.out_edges(v),2))
    adj={e:set(H[e]) for e in H}
    cols={}
    def search(used):
        if len(cols)==len(adj): return True
        cand=[(len(s),len(t),e,s) for e,t in adj.items() if e not in cols
              for s in [{cols[f] for f in t if f in cols}]]
        n,_,e,s=max(cand)
        for a in range(min(used+1,k)):
            if a in s: continue
            cols[e]=a
            if search(max(used,a+1)): return True
            del cols[e]
        return False
    return search(0)
if __name__=='__main__':
    stats=Counter(); witnesses=[]
    for g in nx.graph_atlas_g():
        if len(g)<2 or not nx.is_connected(g): continue
        k=max(dict(g.degree()).values())
        if feasible(g,k,False): kind=1
        elif feasible(g,k,True):kind=0; witnesses.append(sorted(g.edges()))
        else:kind=2
        stats[len(g),kind]+=1
    print(sorted(stats.items()))
    # Release check (added 31 Dec 2026): kind 0 = counterexample; a wrong table or any witness exits nonzero.
    expected={(2,1):1,(3,1):1,(3,2):1,(4,1):6,(5,1):17,(5,2):4,(6,1):109,(6,2):3,(7,1):821,(7,2):32}
    if witnesses: print("COUNTEREXAMPLES", witnesses)
    if dict(stats)!=expected or witnesses: raise SystemExit("table mismatch or counterexample")
