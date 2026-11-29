"""Independent exact check by Codex (OpenAI), written from the note alone; shares no code with certificate.py.
Reads the appendix table from ../paper/backjumping.tex and recomputes every row."""
from fractions import Fraction as F
from itertools import permutations, combinations, product
from functools import lru_cache
from pathlib import Path
import re

X = frozenset(range(5))
T = F(101, 100)
V = F(57946023, 306400000)
scale = 306400000
tex = (Path(__file__).resolve().parent.parent / 'paper' / 'backjumping.tex').read_text()

def subsets(s, nonempty=False):
    s = sorted(s)
    return [frozenset(c) for k in range(int(nonempty), len(s)+1) for c in combinations(s,k)]

def moment(s, t=T):
    s = set(s)
    a = (F(1), F(3,5), F(6,25))
    b = (F(1), F(3,8), F(3,32))
    return F(9,10)**(0 in s) * t**bool(s & {1,2,3,4}) * a[len(s & {1,2})] * b[len(s & {3,4})]

def atoms(t):
    # Directly construct the author's proposed law, independently of moment().
    p = {}
    aa = {(0,0):F(1,25), (1,0):F(9,25), (0,1):F(9,25), (1,1):F(6,25)}
    bb = {(0,0):F(11,32), (1,0):F(9,32), (0,1):F(9,32), (1,1):F(3,32)}
    for bits in product((0,1), repeat=5):
        q = t*aa[bits[1:3]]*bb[bits[3:5]] if any(bits[1:]) else 1-t*F(789,800)
        p[frozenset(i for i in X if bits[i])] = q*(F(9,10) if bits[0] else F(1,10))
    return p

def cond(a,b,t=T):
    return moment(a|b,t)/moment(b,t)

def coind(a,b,t=T):
    checks = 0
    for u in subsets(a, True):
        for w in subsets(b, True):
            for i in a:
                for j in b:
                    ii,jj = frozenset([i]),frozenset([j])
                    eq = (cond(u,w,t)==cond(u,jj,t), cond(w,u,t)==cond(w,ii,t),
                          cond(u,ii|jj,t)==cond(u,ii,t), cond(w,ii|jj,t)==cond(w,jj,t))
                    checks += 4
                    if not all(eq): return False,checks
    return True,checks

def splits(s):
    for a in subsets(s,True):
        if min(s) in a and a != s: yield a,s-a

@lru_cache(None)
def trees(s):
    if len(s)==1: return (next(iter(s)),)
    return tuple((l,r) for a,b in splits(s) for l in trees(a) for r in trees(b))

def leaves(tree):
    return frozenset([tree]) if isinstance(tree,int) else leaves(tree[0])|leaves(tree[1])

def nodes(tree):
    if isinstance(tree,int): return []
    return [tree]+nodes(tree[0])+nodes(tree[1])

def ratio(i,j,t=T):
    return moment({i},t)*moment({j},t)/moment({i,j},t)

def tree_weights(tree,t=T,parent=F(1)):
    if isinstance(tree,int): return {frozenset([tree]):moment({tree},t)/parent}
    a,b=map(leaves,tree)
    vals={ratio(i,j,t) for i in a for j in b}
    if len(vals)!=1: return None
    g=next(iter(vals))
    left=tree_weights(tree[0],t,g)
    right=tree_weights(tree[1],t,g)
    if left is None or right is None: return None
    return {a|b:g/parent, **left, **right}

def represents(tree,t=T):
    weights=tree_weights(tree,t)
    if weights is None: return False
    if any(weights[leaves(n)]<1 for n in nodes(tree)): return False
    for s in subsets(X):
        q=F(1)
        for clade,w in weights.items():
            if clade&s: q*=w
        if q!=moment(s,t): return False
    return True

tree=(0,((1,2),(3,4)))
def bj(order, tree=tree):
    for node in nodes(tree):
        a,b=map(leaves,node)
        first=[i for i in order if i in a|b][:2]
        if (first[0] in a)==(first[1] in a): return False
    return True

def payoff(order,t=T):
    s=set(); row=[None]*5
    for i in order:
        s.add(i); row[i]=moment(s,t)
    return row

def pattern(order): return ''.join('0' if i==0 else 'a' if i<3 else 'b' for i in order)

print('EXACT CHECK: Python fractions.Fraction; no existing checks or explore files imported')
p=atoms(T)
print('atoms:',len(p),'sum=',sum(p.values()),'min=',min(p.values()))
print('four-variable all-fail mass=',1-T*F(789,800))
for s in subsets(X):
    assert sum(q for r,q in p.items() if s<=r)==moment(s)
    inv=sum((-1)**len(r-s)*moment(r) for r in subsets(X) if s<=r)
    assert inv==p[s]
print('all 32 moments and 32 Mobius-inverted atoms: PASS')
for t in (F(0),F(1,2),F(1),T,F(800,789),F(800,789)+F(1,1000000)):
    pp=atoms(t)
    print('t=',str(t),'sum=',sum(pp.values()),'min atom=',min(pp.values()),'valid=',min(pp.values())>=0)

count=0
for n in nodes(tree):
    a,b=map(leaves,n)
    ok,c=coind(a,b); assert ok; count+=c
print('co-independence at all 4 displayed nodes:',count,'equalities PASS (nonempty sets)')
reducible=0
for s in subsets(X):
    if len(s)>=2:
        good=[(a,b) for a,b in splits(s) if coind(a,b)[0]]
        assert good,(s,'irreducible')
        reducible+=1
print('all',reducible,'subsets of size >=2: reducible PASS')
print('conditional values:',*[str(cond(frozenset(a),frozenset(b))) for a,b in
    [({2},{1}),({4},{3}),({1},{3}),({1},{2}),({3},{1}),({3},{4}),({1},{0})]])
print('Bayesian factors:',cond(frozenset([1]),frozenset([3]))/cond(frozenset([1]),frozenset([2])),
      cond(frozenset([3]),frozenset([1]))/cond(frozenset([3]),frozenset([4])),
      cond(frozenset([1]),frozenset([0]))/cond(frozenset([1]),frozenset([3])))
print('all pair ratios:',[(i,j,str(ratio(i,j))) for i,j in combinations(X,2)])
for t in (F(1),T,F(800,789)):
    good=[tr for tr in trees(X) if represents(tr,t)]
    print('representing >=1-factor trees out of',len(trees(X)),'at t=',str(t),':',len(good),good)

x=[F(w,383) for w in (5,54,54,135,135)]
orders=list(permutations(range(5)))
scores={o:sum(a*b for a,b in zip(payoff(o),x)) for o in orders}
patterns={}
for o,score in scores.items():
    pat=pattern(o)
    if pat in patterns: assert patterns[pat]==(score,bj(o))
    patterns[pat]=(score,bj(o))
rows=re.findall(r'\$([ab0]{5})\$\s*&\s*(\d+)\s*&\s*(BJ)?',tex)
assert len(rows)==30 and len({p for p,_,_ in rows})==30
print('APPENDIX: pattern, recomputed payoff * 306400000, BJ, status')
for pat,n,mark in rows:
    score,is_bj=patterns[pat]
    assert score*scale==int(n) and is_bj==bool(mark)
    print(pat,int(score*scale),'BJ' if is_bj else '-', 'CORRECT')
print('orders=',len(orders),'patterns=',len(patterns),'BJ orders=',sum(map(bj,orders)),
      'BJ patterns=',sum(v[1] for v in patterns.values()))
assert max(scores.values())==V
best=sorted(p for p,(v,b) in patterns.items() if v==V)
print('max payoff=',V,'best patterns=',best,'best orders=',sum(v==V for v in scores.values()))
print('worked example row=',list(map(str,payoff((1,3,0,4,2)))),'score=',scores[(1,3,0,4,2)])

tab=tex[tex.index('order & weight'):tex.index('\\bottomrule',tex.index('order & weight'))]
tabrows=re.findall(r'\$([0-4](?:,[0-4]){4})\$\s*&\s*\$(\d+)\$(.*?)\\\\',tab)
assert len(tabrows)==5
weights=[]; mix=[F(0)]*5
for order,w,values in tabrows:
    order=tuple(map(int,order.split(','))); w=int(w); weights.append(w)
    claimed=[F(int(a),int(b)) for a,b in re.findall(r'\\frac\{(\d+)\}\{(\d+)\}',values)]
    assert claimed==payoff(order)
    for i,v in enumerate(payoff(order)): mix[i]+=w*v/F(1828265820)
    print('TABLE 1:',order,'weight=',w,'all 5 entries CORRECT')
assert sum(weights)==1828265820 and mix==[V]*5
print('weight sum=',sum(weights),'all positive=',min(weights)>0)
print('five column averages=',list(map(str,mix)))
best_bj=max(v for o,v in scores.items() if bj(o))
print('best BJ=',best_bj,'pattern=',[p for p,(v,b) in patterns.items() if b and v==best_bj])
print('gap=',V-best_bj,'relative gap=',(V-best_bj)/V,'relative percent=',float(100*(V-best_bj)/V))
print('below-root BJ for every maximizing order=',all(bj(o,tree[1]) for o,v in scores.items() if v==V))

# Boundary t=1: the same certificate still works but other trees can rescue BJ support.
cert_orders=[tuple(map(int,o.split(','))) for o,w,v in tabrows]
for t in (F(1),F(800,789)):
    target=V*t/T
    assert max(sum(a*b for a,b in zip(payoff(o,t),x)) for o in orders)==target
    cols=[sum(F(w,1828265820)*payoff(o,t)[i] for o,w in zip(cert_orders,weights)) for i in range(5)]
    assert cols==[target]*5
    good=[tr for tr in trees(X) if represents(tr,t)]
    print('boundary t=',str(t),'certified value=',target,
          'listed optimal orders BJ in some representing tree=',[any(bj(o,tr) for tr in good) for o in cert_orders])

# Exhaustive independent-game grid, including probability-one locations.
ind_cases=0
for n in range(1,5):
    for pp in product((F(1,4),F(1,2),F(3,4),F(1)),repeat=n):
        oo=[(1-q)/q for q in pp]; total=sum(oo)
        if total==0: continue
        xx=[o/total for o in oo]
        ss=[]
        for order in permutations(range(n)):
            row=[F(0)]*n; running=F(1)
            for i in order: running*=pp[i]; row[i]=running
            ss.append(sum(a*b for a,b in zip(xx,row)))
        assert len(set(ss))==1
        ind_cases+=1
print('independent n=1..4 grid {1/4,1/2,3/4,1}, non-all-one cases:',ind_cases,'Hider equalization PASS')
pp=[F(1,2),F(1,3),F(1,4)]; oo=[(1-q)/q for q in pp]; total=sum(oo)
for mode in ('first odds, uniform remainder','first odds, sorted remainder','odds at every step'):
    result=[F(0)]*3
    for order in permutations(range(3)):
        prob=oo[order[0]]/total
        if mode=='first odds, uniform remainder': prob/=2
        elif mode=='first odds, sorted remainder': prob*=int(order[1]<order[2])
        else: prob*=oo[order[1]]/(oo[order[1]]+oo[order[2]])
        running=F(1)
        for i in order: running*=pp[i]; result[i]+=prob*running
    print('independent p=(1/2,1/3,1/4):',mode, 'column payoffs=',list(map(str,result)))

# A boundary counterexample to the proposed below-root weakening for a fixed tree.
# Attach a sure-success location 5 above the displayed five-location tree.
extended_tree=(5,tree)
x6=x+[F(0)]
def payoff6(order):
    s=set(); row=[None]*6
    for i in order:
        s.add(i); row[i]=moment(s & X)
    return row
orders6=list(permutations(range(6)))
scores6={o:sum(a*b for a,b in zip(payoff6(o),x6)) for o in orders6}
mix6=[sum(F(w,1828265820)*payoff6((5,)+o)[i] for o,w in zip(cert_orders,weights)) for i in range(6)]
assert max(scores6.values())==V and mix6==[V]*5+[F(1)]
below=[o for o in orders6 if bj(tuple(i for i in o if i!=5),tree)]
assert max(scores6[o] for o in below)==best_bj<V
print('six-location fixed-tree below-root weakening: 720 orders checked; value=',V)
print('six-location Searcher certificate columns=',list(map(str,mix6)))
print('orders BJ at every below-root node=',len(below),'their max against x6=',max(scores6[o] for o in below))
print('new core edge factor=1, new leaf success=1; no optimal strategy can use these below-root BJ orders')

# Small counterexample to reading a single edge factor as an unconditional sign.
# Gate G with probability 1/4; conditional on G, a,b have masses
# (00,10,01,11)=(7,8,8,2)/25 and c is independent Bernoulli(1/2).
law3={}
for a,b,c in product((0,1),repeat=3):
    q=F(1,4)*{(0,0):F(7,25),(1,0):F(8,25),(0,1):F(8,25),(1,1):F(2,25)}[a,b]*F(1,2)
    law3[a,b,c]=q+(F(3,4) if (a,b,c)==(0,0,0) else 0)
pa=sum(q for (a,b,c),q in law3.items() if a)
pab=sum(q for (a,b,c),q in law3.items() if a and b)
pac=sum(q for (a,b,c),q in law3.items() if a and c)
pc=sum(q for (a,b,c),q in law3.items() if c)
assert sum(law3.values())==1 and min(law3.values())>=0
assert (pac/pc)/(pab/pa)==2
print('single factor sign counterexample: root stem=1/4, pair factor=2, pair leaves=1/5, third leaf=1/2')
print('Pr(a)=Pr(b)=',pa,'Pr(a,b)=',pab,'Pr(b|a)=',pab/pa,'> Pr(b) despite factor 2')
two_atom={(0,0):F(1,2),(1,1):F(1,2),(0,1):F(0),(1,0):F(0)}
two_pa=sum(q for (a,b),q in two_atom.items() if a)
two_pb=sum(q for (a,b),q in two_atom.items() if b)
two_pab=two_atom[1,1]
assert two_pa==two_pb==two_pab==F(1,2)
print('root-stem omission counterexample: Pr(a)=Pr(b)=Pr(a,b)=1/2; two root-leaf edges alone would give Pr(a,b)=1/4')
print('ALL ASSERTIONS PASSED')
