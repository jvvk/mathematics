"""Independent Z3 cross-checks for the genus paper. Python 3 and z3-solver.
No Lean or thrackle SAT files are read. Rebuild the local equations from
the complete graph and the block from the two tables in Section 4.
"""
from itertools import combinations
import z3 as z

def cancel(binary):
    # Root at 0. Six based triangles form the free cycle coordinates of K5.
    # Restrict a completely unknown alternating form to each K4.
    pairs=list(combinations(range(1,5),2))
    variables={(i,j):(z.Bool if binary else z.Real)(f"b{i}{j}")
               for i,j in combinations(range(6),2)}
    solver=z.Solver()
    def triangle(a,b,c):
        return [(pairs.index((i,j)),s) for i,j,s in ((a,b,1),(b,c,1),(a,c,-1)) if i]
    for subset in combinations(range(5),4):
        for x,y in combinations([triangle(*t) for t in combinations(subset,3)],2):
            if binary:
                value=z.BoolVal(False)
            else:
                value=z.RealVal(0)
            for i,u in x:
                for j,v in y:
                    if i==j:continue
                    t=variables[min(i,j),max(i,j)]
                    if binary:value=z.Xor(value,t)
                    else:value+=u*v*(1 if i<j else -1)*t
            solver.add(z.Not(value) if binary else value==0)
    solver.add(z.Or([v if binary else v!=0 for v in variables.values()]))
    ans=solver.check()
    print('nonzero alternating form undetected on each K4', 'GF(2)' if binary else 'Q',ans)
    assert ans==(z.sat if binary else z.unsat)

def block(hub,removed):
    rows=['234','143','124','213']
    keep=[i for i in '1234' if i!=removed]
    order={i:[j for j in rows[int(i)-1] if j in keep] for i in keep}
    # Represent each dart by its two endpoint names. Crossings are unordered
    # pairs. When two initial segments have identical endpoints we retain the
    # arc name, so parallel segments remain distinct.
    turns={}
    reverse={}
    for i in keep:
        chain=['x' if hub else 's'+i]+[''.join(sorted((i,j))) for j in order[i]]+['t'+i]
        for a,b in zip(chain,chain[1:]):
            reverse[a,i,'+']=(b,i,'-')
            reverse[b,i,'-']=(a,i,'+')
        turns[chain[-1]]=[(i,'-')]
        turns.setdefault(chain[0],[]).append((i,'+'))
    for i,j in combinations(keep,2):
        s='+' if i+j in ('23','24') else '-'
        turns[i+j]=[(i,'+'),(j,s),(i,'-'),(j,'-' if s=='+' else '+')]
    # A colouring constant under the face permutation can use at least n
    # distinct colours iff there are at least n boundary components.
    var={d:z.Int('d'+str(k)) for k,d in enumerate(reverse)}
    solver=z.Solver()
    for a,row in turns.items():
        for k,(i,t) in enumerate(row):
            solver.add(var[reverse[a,i,t]]==var[(a,)+row[(k+1)%len(row)]])
    def at_least(n):
        solver.push()
        for i in range(n):solver.add(z.Or([v==i for v in var.values()]))
        result=solver.check()
        solver.pop()
        return result
    f=4 if removed else 5 if hub else 2
    lo,hi=at_least(f),at_least(f+1)
    chi=len(turns)-len(var)//2+f
    print('identified',hub,'omitted',removed,'faces >=',f,lo,'>=',f+1,hi,'Euler',chi)
    assert lo==z.sat and hi==z.unsat and chi==(2 if removed else 0)

if __name__=='__main__':
    assert __debug__
    print('Z3',z.get_version_string())
    cancel(False)
    cancel(True)
    block(False,None)
    for omit in [None,*'1234']:block(True,omit)
