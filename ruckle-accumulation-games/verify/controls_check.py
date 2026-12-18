import os
_here=os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
for _d in (_here, os.getcwd()):
    if os.path.exists(os.path.join(_d,'check.py')) and os.path.isdir(os.path.join(_d,'certs')):
        os.chdir(_d); break

"""Controls for the Ruckle certificate pipeline (bb5.search5 + check.check).
Known-good: existing certificates must be accepted.
Known positives: the search with N = g(h_j) (the Ruckle value itself, which IS attained) must FIND a family.
Broken variants (must all be rejected by check.py): wrong dual value, scaled dual (infeasible),
dropped branch, truncated tree, N one too small (false claim f<=N-2), H too large (false claim)."""
import pickle, copy, sys
from fractions import Fraction
exec(open('check.py').read().split("if __name__")[0])
chk = check
exec(open('bb5.py').read())
ok=True
def accepts(c):
    try:
        chk(c); return True
    except (AssertionError, IndexError, KeyError) as e:
        return False
good=['certs/cert_7_3_0.pkl','certs/cert_9_5_1.pkl','certs/cert_11_6_2.pkl','certs/cert_12_5_2.pkl','certs/cert_13_7_3.pkl']
good=[g for g in good if __import__('os').path.exists(g)]
for g in good:
    c=pickle.load(open(g,'rb'))
    a=accepts(c); print('good',g,'accepted' if a else 'REJECTED'); ok&=a
    tree=c['tree']
    Ls=[i for i,e in enumerate(tree) if e[0]=='L']
    Bs=[i for i,e in enumerate(tree) if e[0]=='B']
    # 1. wrong dual value: halve all y of first L leaf (value drops below H)
    if Ls:
        d=copy.deepcopy(c); y,mu=d['tree'][Ls[0]][1]
        y2={S:Fraction(v)/2 for S,v in y.items()}
        d['tree'][Ls[0]]=('L',(y2,mu)); r=accepts(d); print(' halved dual value', 'ACCEPTED(bad)' if r else 'rejected'); ok&=not r
        # 2. dual infeasible: scale y by 2
        d=copy.deepcopy(c); y2={S:Fraction(v)*2 for S,v in y.items()}
        d['tree'][Ls[0]]=('L',(y2,mu)); r=accepts(d); print(' doubled dual (infeasible)', 'ACCEPTED(bad)' if r else 'rejected'); ok&=not r
        # 2b. dual uses a set not forced into I: replace a set by the bottom set
        d=copy.deepcopy(c); y,mu=d['tree'][Ls[0]][1]; S0=next(iter(y)); y2=dict(y); v=y2.pop(S0); y2[tuple(range(c['n']-c['k'],c['n']))]=v
        d['tree'][Ls[0]]=('L',(y2,mu)); r=accepts(d); print(' dual on non-forced set', 'ACCEPTED(bad)' if r else 'rejected'); ok&=not r
    # 3. dropped branch: remove first B node's include-subtree (delete B entry and the next entry)
    def size(t,i):
        if t[i][0]!='B': return 1
        a=size(t,i+1); return 1+a+size(t,i+1+a)
    if Bs:
        # dropped branch: the exclude-branch of the root is replaced by a bare count leaf ('C')
        d=copy.deepcopy(c); t=d['tree']; a=size(t,1); b=size(t,1+a)
        d['tree']=t[:1+a]+[('C',)]+t[1+a+b:]; r=accepts(d); print(' dropped exclude-branch','ACCEPTED(bad)' if r else 'rejected'); ok&=not r
        # dropped branch: the include-branch of the root is replaced by ('C',)
        d=copy.deepcopy(c); t=d['tree']; d['tree']=[t[0],('C',)]+t[1+a:]; r=accepts(d); print(' dropped include-branch','ACCEPTED(bad)' if r else 'rejected'); ok&=not r
    d=copy.deepcopy(c); d['tree']=d['tree'][:-1]; r=accepts(d); print(' truncated tree','ACCEPTED(bad)' if r else 'rejected'); ok&=not r
    # 4. N one too small: false claim
    d=copy.deepcopy(c); d['N']=c['N']-1; r=accepts(d); print(' N-1 (false claim)','ACCEPTED(bad)' if r else 'rejected'); ok&=not r
    # 5. H too large: next breakpoint + 1/100
    d=copy.deepcopy(c); d['H']=Fraction(c['H'])+Fraction(1,100); r=accepts(d); print(' H+1/100 (false claim)','ACCEPTED(bad)' if r else 'rejected'); ok&=not r
# Known positives for the search: N = Ruckle value (attained) must be found, and the found family must be
# verified exactly: its fractional cover < H via an explicit primal a (sorted).
for (n,k,j) in [(7,3,0),(9,5,1),(10,4,1),(11,6,2)]:
    st=gsteps(n,k); N=st[j][1]; H=st[j+1][0]
    order,stats,found,tree=search5(n,k,N,H)
    # also the honest search with N+1 must produce an accepted certificate
    order2,stats2,found2,tree2=search5(n,k,N+1,H)
    c2={'n':n,'k':k,'N':N+1,'H':H,'tree':tree2}
    a=accepts(c2) and not found2
    print('known positive',(n,k,j),'found' if found else 'NOT FOUND','size',len(found[0]) if found else None,'| fresh cert accepted:',a)
    ok&= bool(found) and len(found[0])>=N and a
# 6. a broken search variant: claim the found family (size N) is impossible, i.e. a cert for N with tree from N+1 run
    d={'n':n,'k':k,'N':N,'H':H,'tree':tree2}; r=accepts(d); print(' N+1 tree reused for N','ACCEPTED(bad)' if r else 'rejected'); ok&=not r
print('CONTROLS PASS' if ok else 'CONTROLS FAIL')
