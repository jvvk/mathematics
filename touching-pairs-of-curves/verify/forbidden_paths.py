"""First search for Lemma 6.1 (Table 4): exhaustive rotation check by face counts. Python 3, no dependencies."""
from itertools import product

# Darts at a meeting of A,B are A-in, B-in, A-out, B-out, respectively.
ROT = ('0123','0321','0132','0213','0231','0312')

def sphere(ground, orders, kinds):
    turn, flip = {}, {}
    def vertex(L):
        turn.update(zip(L,L[1:]+L[:1]))
    vertex([('O',i) for i in ground])
    for i,L in enumerate(orders):
        p = ('O',i)
        for j in L:
            q = (i,j,'in')
            flip[p],flip[q] = q,p
            p = (i,j,'out')
        q = ('end',i)
        flip[p],flip[q] = q,p
        vertex([q])
    for (a,b),t in kinds.items():
        D = [(a,b,'in'),(b,a,'in'),(a,b,'out'),(b,a,'out')]
        vertex([D[int(k)] for k in ROT[t]])
    faces = 0
    while turn:
        p = next(iter(turn))
        faces += 1
        while p in turn:
            p = flip[turn.pop(p)]
    return faces == 1 + len(kinds)

def extend(ground,orders,kinds,allowed,check):
    # New arc k grows from O. Each recursive call adds its next meeting.
    k = len(orders)-1
    if len(orders[k]) == k:
        yield orders,kinds
        return
    for i in range(k):
        if i in orders[k]: continue
        a,b = (i,k) if i%2==0 else (k,i)  # A first for path edges
        L = orders[i]
        for j in range(len(L)+1):
            new = orders.copy()
            new[i] = L[:j]+[k]+L[j:]
            new[k] = orders[k]+[i]
            if not check(i,new[i],k): continue
            for t in allowed(i,k):
                M = kinds.copy()
                M[a,b] = t
                if sphere(ground,new,M):
                    yield from extend(ground,new,M,allowed,check)

def counts(t,u,v,w,ground=None):
    n = 2+len(w)
    if ground is None:
        A,B = list(range(0,n,2)),list(range(1,n,2))
        if w[0]=='-': A.reverse()
        if w[1]=='-': B.reverse()
        ground = A+B
    def allowed(i,k):
        return [t] if i==k-1 else [0,1]
    def check(i,L,k):
        if i==0 or i!=k-1: return True
        earlier = L.index(i-1)<L.index(k)
        return earlier == ((w[i-1]=='+') == bool((u,v)[(i-1)%2]))
    states = [([[]],{})]
    result = []
    for k in range(1,n):
        G = [x for x in ground if x<=k]
        states = [s for o,m in states for s in extend(G,o+[[]],m,allowed,check)]
        result.append(len(states))
    return result

TABLE = {2:['++++','++++','++','+++'],
         3:['+-','+++','+++','+-'],
         4:['+++','--','----','++++'],
         5:['-+','+++','+++','-+']}
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for t in TABLE:
        for u,v in product([0,1],repeat=2):
            w = TABLE[t][2*u+v]
            C = counts(t,u,v,w)
            print(t,u,v,w,*C,flush=True)
            assert C[-1]==0 and all(C[:-1])   # impossible only at the last arc, so the search is not vacuous
