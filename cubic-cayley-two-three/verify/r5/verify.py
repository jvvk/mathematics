"""All finite certificates in round5.md. Python 3, no third-party packages."""
from itertools import product, permutations
from collections import Counter
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')


M = (10,8,6,19,17,15,2,14,1,13,0,18,16,9,7,5,12,4,11,3)
faces = [(0,1,8,9,10),(0,19,3,2,1),(0,10,11,18,19),(1,2,6,7,8),
         (2,3,4,5,6),(3,19,18,17,4),(4,17,16,15,5),(5,15,14,7,6),
         (7,14,13,9,8),(9,13,12,11,10),(11,12,16,17,18),(12,13,14,15,16)]
opp = (6,11,7,10,9,8,0,2,5,4,3,1)
alpha = (1,0,10,9,13,12,11,18,19,3,2,6,5,4,17,16,15,14,7,8)
beta = (0,19,18,11,12,16,17,4,3,2,1,8,7,6,5,15,14,13,9,10)

def add(a,b):
    assert len(a)==len(b)
    return tuple(x+y for x,y in zip(a,b))
def mul(k,a):
    return tuple(k*x for x in a)
def sub(a,b):
    return add(a,mul(-1,b))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def det(rows):
    if not rows: return 1
    return sum((-1)**i * x * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]) if x)
def comp(a,b):
    return tuple(a[x] for x in b)
def group(a,b):
    q=[tuple(range(len(a)))]
    for g in q:
        for s in [a,b]:
            h=comp(g,s)
            if h not in q: q.append(h)
    return q
def check_group():
    a=(1,0,3,2,4)
    b=(0,2,4,3,1)
    e=tuple(range(5))
    A=group(a,b)
    assert len(A)==60 and comp(a,a)==e and comp(comp(b,b),b)==e
    # All generating pairs form one S5 orbit.
    pairs={(g,h) for g in A for h in A if comp(g,g)==e
           and comp(h,comp(h,h))==e and len(group(g,h))==60}
    def conj(p,x):
        return comp(comp(p,x),tuple(p.index(i) for i in e))
    assert pairs=={(conj(p,a),conj(p,b)) for p in permutations(e)}
    D=group(alpha,beta)
    assert len(D)==60
    iso=dict(zip(A,D))
    assert all(iso[comp(x,y)]==comp(iso[x],iso[y]) for x in A for y in A)
    edges={(i,j) for i in range(20) for j in [(i+1)%20,(i-1)%20,M[i]]}
    assert {(g[0],g[1]) for g in D}==edges and len(edges)==60
    assert alpha[0:2]==(1,0) and beta[0]==0
    def rot(f):
        i=f.index(min(f))
        return f[i:]+f[:i]
    assert Counter((f[i-1],f[i]) for f in faces for i in range(5))==Counter(edges)
    actions=[tuple(faces.index(rot(comp(g,f))) for f in faces) for g in D]
    assert {p[0] for p in actions}==set(range(12))
    assert all(p[opp[i]]==opp[p[i]] for p in actions for i in range(12))
    P=[p for p in actions if p[0]==0]
    assert len(P)==5 and {p[1] for p in P}=={1,2,3,8,9}
    assert all(p[6]==0 and {p[i] for i in (1,2,3,8,9)}=={11,7,10,5,4}
               for p in actions if p[0]==6)
    print('A5 pairs, arcs, faces, stabilizer:',len(pairs),len(edges),len(faces),len(P))

zero=(0,)*6
z=(1,0,0,0,0,0)
V=[(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1),
   (0,-1,1,0,0,1),(0,0,0,1,-1,1),(0,0,0,1,0,0),(-1,0,-1,1,-1,0),(-1,0,0,0,-1,0)]
volt={}
for i in range(20):
    j=(i+1)%20
    volt[i,j]=z if j==0 else zero
    volt[j,i]=mul(-1,volt[i,j])
for i,v in zip([i for i in range(20) if i<M[i]],V):
    volt[i,M[i]]=v
    volt[M[i],i]=mul(-1,v)

def check_faces():
    values=[]
    for f in faces:
        h=zero
        for i in range(5): h=add(h,volt[f[i-1],f[i]])
        values.append(h)
    assert all(values[i]==mul(-1,values[opp[i]]) for i in range(12))
    assert abs(det(values[:6]))==1
    print('face basis:',values[:6], 'det',det(values[:6]))

words=[(7,13,8,0,11,17,3,18,10,1),(5,14,6,3,0,11,19,2),
       (5,16,13,8,0,9,12,17),(5,14,6,1,7,15,4,16,11,17)]
# Each row describes the chord source and the signed step back to the
# preceding chord target, as an edge in its infinite column.
def switch(word):
    t=zero
    rows=[]
    for i,x in enumerate(word):
        prev=M[word[i-1]]
        d=1 if prev==(x+1)%20 else -1
        assert (x+d)%20==prev
        rows.append((t[1:],20*t[0]+x,d))
        y=word[(i+1)%len(word)]
        t=add(add(t,volt[x,M[x]]),volt[M[x],y])
    assert t==zero and len(set(c for c,x,d in rows))==len(word)
    return rows
sw=[switch(w) for w in words]
W=[(-2,1,-1,2,1),(0,0,0,-1,1),(0,1,0,1,0),(0,0,1,1,0),(2,-2,0,-1,0)]
S=sorted(c for c,x,d in sw[2])
base=min(S)
S=[sub(c,base) for c in S]
q=(1,2,2,6,6)
C=[add(tuple(dot(row,w) for row in zip(*W)),s)
   for w in product(range(2),repeat=5) for s in S]
index={c:i for i,c in enumerate(C)}
def translate(f,h):
    return [(add(c,h),x,d) for c,x,d in f]
catalog=[]
for f in sw:
    first=min(c for c,x,d in f)
    for c in C:
        g=translate(f,sub(c,first))
        if all(u in index for u,x,d in g):catalog.append(g)

order=[52,22,45,30,36,36,8,30,19,37,26,8,23,46,31,13,58,42,17,38,55,11,50,45,
       1,24,44,10,29,31,39,35,51,29,57,26,33,43,18,58,27,48,36,28,1,9,20,40,55,
       54,47,47,20,52,32,40,34,25,2,21,9,53,49]
# (sign of parent relative to child, offset for word 2, insertion index)
links=[(-1,(2,0,2,0,-1),47),(-1,(2,-1,1,-1,-1),0),(1,(2,0,1,-1,0),0),
       (-1,(0,1,0,1,0),18),(-1,(0,1,1,1,0),0)]

def pieces(j):
    L=[catalog[i] for i in order]
    if j>=0:
        sign,h,k=links[j]
        L.insert(k,translate(sw[2],h))
    return L
def schedule(j):
    end={}
    removed=[]
    inserted=[]
    parent=[]
    for g in pieces(j):
        k=max((end.get(c,-1)-min(x,x+d))//20+1 for c,x,d in g)
        for i,(c,x,d) in enumerate(g):
            t=20*k+x
            assert 0<=min(t,t+d) and max(t,t+d)<280
            assert end.get(c,-1)<min(t,t+d)
            end[c]=max(t,t+d)
            if c not in index:parent.append(c)
            u,y,e=g[(i+1)%len(g)]
            v=20*k+y+e
            assert M[t%20]==v%20
            assert volt[t%20,v%20]==(v//20-t//20,)+sub(u,c)
            removed.append(((c,t),(c,t+d)))
            inserted.append(((c,t),(u,v)))
    assert len(parent)==int(j>=0)
    if parent:
        assert sub(parent[0],mul(2*links[j][0],W[j])) in index
    assert set(end)==set(C+parent)
    return removed,inserted,max(end.values()),parent

def trace(j):
    removed,inserted,top,parent=schedule(j)
    # Use the entire length-280 polygons, including a dummy old polygon.
    n=280*(len(C)+len(parent))
    ids=dict(index)
    if parent:ids[parent[0]]=len(C)
    def num(p):return ids[p[0]]*280+p[1]
    def prev(v):return v-1 if v%280 else v+279
    def succ(v):return v+1 if v%280!=279 else v-279
    adj=[[prev(v),succ(v)] for v in range(n)]
    for a,b in removed:
        u,v=num(a),num(b)
        adj[u].remove(v)
        adj[v].remove(u)
    for a,b in inserted:
        u,v=num(a),num(b)
        assert len(adj[u])==len(adj[v])==1
        adj[u].append(v)
        adj[v].append(u)
    seen=bytearray(n)
    p,v=-1,0
    while not seen[v]:
        seen[v]=1
        r,s=adj[v]
        p,v=v,(r if s==p else s)
    assert v==0 and all(seen)
    port=index[sub(parent[0],mul(2*links[j][0],W[j]))] if parent else '-'
    print(j,len(pieces(j)),len(removed),top,port,n)

if __name__=='__main__':
    assert __debug__
    check_group()
    check_faces()
    assert det(W)==8 and all(dot(q,w)%8==0 for w in W)
    assert {dot(q,s)%8 for s in S}==set(range(8))
    assert len(index)==len(C)==256
    print('switch lengths, tile, catalog:',list(map(len,sw)),len(index),len(catalog))
    print('case switches cuts max_level parent_column cycle_length')
    for j in range(-1,5):trace(j)
    ports=[]
    for i in range(5):
        cut,_,_,p=schedule(i)
        ((c,x),(_,y)),=[e for e in cut if e[0][0]==p[0]]
        h=sub(c,mul(2*links[i][0],W[i]))
        ports.append((index[h],min(x,y)))
        for j in range(-1,5):
            assert all(v!=h or {x,y}.isdisjoint([a,b])
                       for (v,a),(_,b) in schedule(j)[0] if v in index)
    assert len({c for c,r in ports})==5
    print('free ports:',ports)
