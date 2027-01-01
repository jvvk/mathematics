"""End-to-end tests. These are extra checks, not used in the proof."""
from verify import tile, components, check_walk
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')


def split(n):
    if n <= 5:
        assert n >= 3
        return [n]
    return [4 if n%4==0 else 3] + split(n-(4 if n%4==0 else 3))


def starts(n):
    parts = split(n)
    return [(sum(parts[:j]),s) for j,s in enumerate(parts)]


def make_cycle(m,kind):
    W,H = {'P':(2*m,m),'B':(m,m),'F':(m,m//2)}[kind]
    g = {}
    counts = [0,0]
    for iy,(y,h) in enumerate(starts(H)):
        for ix,(x,w) in enumerate(starts(W)):
            side = 1 if ix else (2 if iy else 0)
            offset = 4*(m-4) if (ix+iy)%2 else 0
            local,cells,k,ends = tile(w,h,side,0)
            def label(u):
                i,j = divmod(u,k)
                a,b = cells[i]
                return x+a,y+b,offset+j
            def add(a,b):
                g.setdefault(a,set()).add(b)
                g.setdefault(b,set()).add(a)
            if side:
                for i in [w*h,w*h+1]:
                    for j in range(k-1):
                        a,b = label(i*k+j),label(i*k+j+1)
                        g[a].remove(b)
                        g[b].remove(a)
                # Track the old path starting at end 0 to determine the pairing.
                prev,cur = None,label(ends[0])
                while True:
                    nex = g[cur] - {prev}
                    if not nex:break
                    assert len(nex)==1
                    prev,cur = cur,nex.pop()
                assert cur in (label(ends[2]),label(ends[3]))
                p = int(cur==label(ends[3]))
                counts[p]+=1
                local,_,_,_ = tile(w,h,side,p)
            for u in local:
                for v in local[u]:
                    if u>=v:continue
                    if v-u==k-1 and u//k==v//k:
                        a,b,_ = label(u)
                        prev = label(v)
                        for j in range(k,4*m+1):
                            cur = (a,b,(j+offset)%(4*m))
                            add(prev,cur)
                            prev=cur
                    else:
                        add(label(u),label(v))
    assert len(g)==W*H*4*m
    assert all(len(l)==2 for l in g.values()) and len(components(g))==1
    cur,prev = (0,0,0),None
    word=[]
    for _ in g:
        prev,cur = cur,min(g[cur]-{prev})
        word.append(cur[2]%4)
    check_walk(m,kind,word)
    return len(word),counts


if __name__=='__main__':
    for m in [8,9,10,11,13,14,17,24]:
        for kind in 'PB'+'F'*(m%2==0):
            n,counts=make_cycle(m,kind)
            print(m,kind,n,*counts)
