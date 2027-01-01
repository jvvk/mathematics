if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

def instances():
    for n,k in [(4,2),(4,4),(6,3)]:
        for d in (1,3):
            yield n,k,d

def graph(n,k,d):
    m=n*d
    t=2 if d==3 else 0
    h=m//2
    # v^n = u^(nt) H with H = z^(m/2) in all six cases (Section C, small cases).
    c=h
    def reduce(i,j,l):
        q,j=divmod(j,n)
        i+=q*t*n
        l+=q*c
        q,i=divmod(i,m)
        l+=q*h
        return ((l%k)*n+j)*m+i
    N=m*n*k
    E=[[None]*3 for _ in range(2*N)]
    for i in range(m):
        for j in range(n):
            for l in range(k):
                x=reduce(i,j,l)
                for a,y in enumerate([x,reduce(i+1,j,l),reduce(i,j+1,l+i)]):
                    E[x][a]=y+N
                    assert E[y+N][a] is None
                    E[y+N][a]=x
    return E
def find(E):
    from ortools.sat.python import cp_model
    model=cp_model.CpModel()
    arcs=[(i,j,model.new_bool_var('')) for i,L in enumerate(E) for j in L]
    model.add_circuit(arcs)
    s=cp_model.CpSolver()
    s.parameters.num_workers=1
    assert s.solve(model) in [cp_model.OPTIMAL,cp_model.FEASIBLE]
    nxt={i:j for i,j,b in arcs if s.value(b)}
    x=0
    word=''
    for _ in E:
        word+=str(E[x].index(nxt[x]))
        x=nxt[x]
    return word
def verify():
    from pathlib import Path
    words=Path(__file__).with_name('small.txt').read_text().split()
    assert len(words)==len(list(instances()))
    for data,word in zip(instances(),words):
        E=graph(*data)
        seen=set()
        x=0
        for c in word:
            assert x not in seen
            seen.add(x)
            x=E[x][int(c)]
        assert x==0 and len(seen)==len(E)
        print('small',*data,len(E))
if __name__=='__main__':
    with open('small.txt','w') as f:
        for data in instances():
            print(data)
            print(find(graph(*data)),file=f,flush=True)
    verify()
