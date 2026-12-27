"""Builds F, F+ and the gluing of the paper from their descriptions, and tests Propositions 4 and 5 and Lemma 6 with networkx.
Usage: family.py [SEED [ff]]; ff also glues F to F (slower). Exit 1 on failure."""
import itertools,random,sys,networkx as nx
def ms(H):
    L=[frozenset(c) for c in nx.find_cliques(nx.complement(H))];a=max(map(len,L));return a,[c for c in L if len(c)==a]
def one_edge_sets(G,a):
    """edges e for which some (a+1)-set induces exactly e  (equivalently e is critical)"""
    ok=set()
    for e in list(G.edges):
        H=G.copy();H.remove_edge(*e)
        if ms(H)[0]==a+1:ok.add(frozenset(e))
    return ok
def F():
    G=nx.Graph([("a","a'"),("b","b'")])
    for x in("a","a'"):
        for y in("b","b'"):
            t=x+y;G.add_edges_from([((t,"tip"),(t,x)),((t,"tip"),(t,y)),((t,x),(t,y)),((t,x),x),((t,y),y),((t,"tip"),"u" if t in("ab","a'b'") else "w")])
    return G
def Fplus():
    """F with a vertex c joined to the four corners (19 vertices)."""
    G=F();G.add_edges_from(("c",v) for v in("a","a'","b","b'"));return G
def glue(G1,x,y,G2,z,Z1):
    G=nx.Graph();Z=set(G2[z]);Z1=set(Z1);assert G1.has_edge(x,y) and Z1 and Z-Z1
    G.add_edges_from(((1,p),(1,q)) for p,q in G1.edges if {p,q}!={x,y});G.add_nodes_from((1,p) for p in G1)
    G.add_edges_from(((2,p),(2,q)) for p,q in G2.edges if z not in(p,q))
    G.add_edges_from(((1,x if w in Z1 else y),(2,w)) for w in Z);return nx.convert_node_labels_to_integers(G)
def nu(M):return min(len(A&B) for A in M for B in M)
def stats(G):
    a,M=ms(G);return a,nu(M),len(one_edge_sets(G,a))==G.number_of_edges() and nx.is_connected(G)
def randglue(R,G1,G2):
    x,y=R.choice(list(G1.edges));z=R.choice([v for v in G2 if G2.degree(v)>1]);Z=sorted(G2[z],key=str);R.shuffle(Z);return glue(G1,x,y,G2,z,Z[:R.randint(1,len(Z)-1)])
def need(c,m):
    if not c:print("FAILED:",m);sys.exit(1)
if __name__=="__main__":
    f=F();a,k,c=stats(f);print("F: n",len(f),"m",f.size(),"alpha",a,"overlap",k,"critical+connected",c);need((len(f),f.size(),a,k,c)==(18,26,7,1,True),"F")
    g=Fplus();a,k,c=stats(g);print("F+: n",len(g),"m",g.size(),"alpha",a,"overlap",k,"critical+connected",c);need((len(g),g.size(),a,k,c)==(19,30,7,1,True),"F+")
    R=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1);pool=[nx.complete_graph(3),nx.complete_graph(4),nx.cycle_graph(5),nx.complete_graph(5)];N=0
    for _ in range(150):
        A,B=R.choice(pool),R.choice(pool);G=randglue(R,A,B);s,p,q=stats(G),stats(A),stats(B);N+=1
        need(s[2] and s[0]==p[0]+q[0] and s[1]>=p[1]+q[1],"glue small")
        if len(G)<=13:pool.append(G)
    for A in(nx.complete_graph(3),nx.complete_graph(4),nx.cycle_graph(5)):
        for P,Q in((A,f),(f,A)):
            s=stats(randglue(R,P,Q));N+=1;need(s[2] and s[0]==7+stats(A)[0] and s[1]>=1,"glue F")
    print("gluings checked",N)
    if len(sys.argv)>2:
        s=stats(randglue(R,f,f));print("F+F: alpha, overlap, critical",s);need(s[0]==14 and s[1]>=2 and s[2],"F+F")
    print("ALL OK")
