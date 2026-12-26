import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import networkx as nx
import numpy as np
from itertools import product,permutations,combinations
from math import prod
def compare(g,tag,local=True):
    g=nx.convert_node_labels_to_integers(g)
    n=len(g)
    # A cycle basis independent of any embedding. One bit per basis cycle.
    basis=nx.cycle_basis(g)
    masks={e:0 for e in g.edges}
    for i,cycle in enumerate(basis):
        for a,b in nx.utils.pairwise(cycle,cyclic=True):
            masks[(a,b) if (a,b) in masks else (b,a)]|=1<<i
    masks.update({(b,a):x for (a,b),x in list(masks.items())})
    def outer(a,b):
        return tuple(b if a>>i&1 else 0 for i in range(len(basis)))
    def add(A,B):return tuple(a^b for a,b in zip(A,B))
    edge=(0,)*len(basis)
    for e in g.edges:edge=add(edge,outer(masks[e],masks[e]))
    opts=[]
    for v in g:
        f,*rest=g[v]
        o=[]
        for r in permutations(rest):
            order=(f,)+r
            A=(0,)*len(basis)
            before=0
            for w in order:
                x=masks[v,w]
                A=add(A,outer(before,x))
                before^=x
            assert not before
            o.append((dict(zip(order,order[1:]+order[:1])),A))
        opts.append(o)
    def genus(assignment):
        A=edge
        for _,x in assignment:A=add(A,x)
        assert all((a>>i)&1==0 for i,a in enumerate(A))
        piv={}
        for row in A:
            while row:
                z=row&-row
                if z not in piv:
                    piv[z]=row
                    break
                row^=piv[z]
        assert len(piv)%2==0
        return len(piv)//2
    dims=tuple(map(len,opts))
    Y=np.fromiter(map(genus,product(*opts)),dtype=np.int16).reshape(dims)
    print(tag,np.bincount(Y.ravel()).tolist(),end=' ')
    if not local:
        print()
        return
    # Independently try every plane reference. Transform the genus array
    # into matrices indexed by exterior choices and interior choices.
    for idx in np.argwhere(Y==0):
        B=[opts[i][j][0] for i,j in enumerate(idx)]
        unseen=set(masks)
        faces=[]
        while unseen:
            a,b=min(unseen)
            f={}
            while (a,b) in unseen:
                unseen.remove((a,b))
                f[b]=a
                a,b=b,B[b][a]
            faces.append(f)
        assert len(faces)==len(basis)+1
        changed=[]
        for i,choices in enumerate(opts):
            changed.append(np.array([sum(1<<h for h,f in enumerate(faces) if i in f and r[f[i]]!=B[i][f[i]]) for r,_ in choices],dtype=np.int32))
        checks=one=two=0
        for mask in range(1,1<<n):
            I=[i for i in g if mask>>i&1]
            O=[i for i in g if i not in I]
            cols=prod(dims[i] for i in I)
            y=Y.transpose(O+I).reshape(-1,cols)
            base=Y[tuple(slice(None) if i in O else idx[i] for i in g)].reshape(-1)
            limit=Y[tuple(slice(None) if i in I else idx[i] for i in g)].max()
            cost=np.zeros(cols,np.int16)
            bad={}
            stride=cols
            for i in I:
                stride//=dims[i]
                x=changed[i][(np.arange(cols)//stride)%dims[i]]
                cost+=np.bitwise_count(x)//2
                bad[i]=x
            J=[h for h,f in enumerate(faces) if set(f)<=set(I)]
            touched={h:sum(((bad[i]>>h)&1)<<i for i in faces[h]) for h in J}
            zero=np.zeros(cols,bool)
            single=zero.copy()
            mark=zero.copy()
            almost=zero.copy()
            for x in touched.values():
                zero|=x==0
                single|=(x&(x-1))==0
            for h,j in combinations(J,2):
                meet=faces[h].keys()&faces[j].keys()
                if meet:
                    x=touched[h]|touched[j]
                    mark|=x==0
                    for i in meet:almost|=(x&~(1<<i))==0
            for k in range(int(Y.max())+1):
                high=y>=k
                valid=high.any(axis=1)
                mc=np.where(high,cost,999).min(axis=1)
                assert (mc[valid]<=limit).all()
                checks+=int((y==k).any(axis=1).sum())
                aa=(base<k)&(high&single&(cost==mc[:,None])).any(axis=1)
                bb=(base<k)&(high&almost).any(axis=1)
                assert ((y[aa]==k-1)&zero).any(axis=1).all()
                assert ((y[bb]==k-1)&mark).any(axis=1).all()
                one+=int(aa.sum())
                two+=int(bb.sum())
        print((checks,one,two),end=' ',flush=True)
    print()
for g in nx.graph_atlas_g():
    if 4<=len(g)<=6 and min(dict(g.degree).values())>=3 and nx.is_biconnected(g) and nx.edge_connectivity(g)>=3 and nx.is_planar(g):compare(g,g.name)
compare(nx.cubical_graph(),'cube')
compare(nx.circular_ladder_graph(7),'prism7',False)
compare(nx.truncated_tetrahedron_graph(),'truncatedTetra',False)
compare(nx.complete_graph(5),'K5',False)
