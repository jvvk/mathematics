"""A5 x L_7 coset graph (5880 vertices): own Posa rotation-extension search with restarts; cycle walk-checked."""
import sys, os, random, time
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a5_sat import product, comp_perm, comp_L, A5, generated
def coset_graph(els,mul,a,b):
    b2=mul(b,b); rep={g:min(g,mul(g,b),mul(g,b2)) for g in els}
    V=sorted(set(rep.values())); idx={v:i for i,v in enumerate(V)}; adj=[set() for _ in V]
    for v in V:
        for g in (v,mul(v,b),mul(v,b2)):
            w=idx[rep[mul(g,a)]]; adj[idx[v]].add(w); adj[w].add(idx[v])
    return [sorted(s) for s in adj]
def posa(adj,r,steps):
    n=len(adj); path=[r.randrange(n)]; pos={path[0]:0}
    for _ in range(steps):
        end=path[-1]
        if len(path)==n and path[0] in adj[end]: return path
        free=[w for w in adj[end] if w not in pos]
        if free:
            w=r.choice(free); pos[w]=len(path); path.append(w); continue
        if r.random()<0.02: path.reverse(); pos={v:i for i,v in enumerate(path)}; continue
        cand=[w for w in adj[end] if w!=path[-2]]
        w=r.choice(cand); i=pos[w]
        path[i+1:]=path[i+1:][::-1]
        for k in range(i+1,len(path)): pos[path[k]]=k
    return None
if __name__=='__main__':
  q=7; els,mul,e=product(comp_perm(A5), comp_L(q,2)); n=len(els); rnd=random.Random(q)
  inv=[x for x in els if x!=e and mul(x,x)==e]; tri=[x for x in els if x!=e and mul(x,mul(x,x))==e]
  done=0; t0=time.time()
  while done<2:
      a,b=rnd.choice(inv),rnd.choice(tri)
      if not generated([a,b],mul,e,n): continue
      done+=1; adj=coset_graph(els,mul,a,b); res='UNKNOWN'
      for seed in range(40):
          p=posa(adj,random.Random(seed),3_000_000)
          if p:
              assert len(set(p))==len(adj) and all(p[(i+1)%len(p)] in adj[p[i]] for i in range(len(p)))
              res=f'HAM (seed {seed})'; break
          if time.time()-t0>1100: break
      print(f'A5 x L_7 |G|={n} |X|={len(adj)} pair {done}: {res}', flush=True)
