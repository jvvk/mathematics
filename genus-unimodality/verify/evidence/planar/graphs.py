import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import networkx as nx
from itertools import combinations
from math import prod,factorial

def emit(tag,g):
    g=nx.convert_node_labels_to_integers(g)
    assert nx.is_connected(g)
    print(tag,len(g),g.size(),prod(factorial(d-1) for v,d in g.degree),*(x for e in g.edges for x in e))
mods={}
for g in nx.graph_atlas_g():
    if len(g)<4 or min(dict(g.degree).values())<3 or not (nx.is_biconnected(g) and nx.edge_connectivity(g)>=3 and nx.is_planar(g)):continue
    emit(g.name+'k'+str(nx.node_connectivity(g)),g)
    if len(g)<=6:
        for u,v in combinations(g,2):
            h=g.copy()
            if h.has_edge(u,v): h.remove_edge(u,v)
            else: h.add_edge(u,v)
            if not any(nx.is_isomorphic(h,j) for j in mods.values()): mods[g.name+'edit'+str(u)+str(v)]=h
for t,h in mods.items(): emit(t,h)
for length in [3,4,5,6,7,8,9,10,11,12]:
    g=nx.circular_ladder_graph(length)
    emit('prism'+str(length),g)
    if length<=4:
        h=nx.Graph()
        for v in g:
            h.add_edges_from(combinations([(v,w) for w in g[v]],2))
        for u,v in g.edges: h.add_edge((u,v),(v,u))
        assert nx.is_planar(h) and nx.node_connectivity(h)==3
        emit('trianglePrism'+str(length),h)
emit('truncatedTetra',nx.truncated_tetrahedron_graph())
