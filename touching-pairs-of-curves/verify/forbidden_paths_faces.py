"""Second search for Lemma 6.1 (Table 4). Shares no code with forbidden_paths.py.
Each new arc is drawn through the faces of a planar map, so every state is planar by construction:
the tip sits in a face; choose a boundary edge side of that face on an arc not met yet; cross it or touch it."""
import sys
from itertools import product
TYPES = {2:'0132',3:'0213',4:'0231',5:'0312'}   # ccw darts: A-in, B-in, A-out, B-out = 0,1,2,3
TABLE = {2:['++++','++++','++','+++'],3:['+-','+++','+++','+-'],4:['+++','--','----','++++'],5:['-+','+++','+++','-+']}

class Map:
    # dart d, reverse d^1; even dart runs away from O along its arc
    def __init__(s): s.rot={'O':[]}; s.org={}; s.arc={}; s.n=0; s.orders=[]
    def copy(s):
        m=Map(); m.rot={v:l[:] for v,l in s.rot.items()}; m.org=dict(s.org); m.arc=dict(s.arc); m.n=s.n
        m.orders=[o[:] for o in s.orders]; return m
    def edge(s,u,v,a):
        d=s.n; s.n+=2; s.org[d]=u; s.org[d+1]=v; s.arc[d]=s.arc[d+1]=a; return d
    def left_face(s,d):
        out=[]; e=d
        while True:
            out.append(e); t=e^1; r=s.rot[s.org[t]]; e=r[r.index(t)-1]
            if e==d: return out
    def start(s,k,ground):
        d=s.edge('O',('tip',k),k); s.rot[('tip',k)]=[d+1]
        rank={g:i for i,g in enumerate(ground)}
        r=s.rot['O']; j=0
        while j<len(r) and rank[s.arc[r[j]]]<rank[k]: j+=1
        r.insert(j,d); s.orders.append([])

def rotation(cyc,i,k):
    a=i if i%2==0 else k     # A = even label
    s=''.join(str((0 if x==a else 1)+(2 if out else 0)) for x,out in cyc); z=s.index('0'); return s[z:]+s[:z]

def moves(m,k):
    tip=('tip',k); last=m.rot[tip][0]
    for d in m.left_face(last):
        i=m.arc[d]
        if i==k or i in m.orders[k]: continue
        for how in ('cross','inout','outin'):
            x=m.copy(); v=('m',i,k); old_end=x.org[d^1]
            # split d: u -> v -> w
            fwd=d%2==0
            if fwd:
                e=x.edge(v,old_end,i); r=x.rot[old_end]; r[r.index(d^1)]=e+1; x.org[d^1]=v; back,on=d^1,e
            else:  # d runs towards O: the piece kept by d is u..v, new even dart runs old_end -> v
                e=x.edge(old_end,v,i); r=x.rot[old_end]; r[r.index(d^1)]=e; x.org[d^1]=v; back,on=d^1,e+1
            into=last                       # reverse dart of the arriving piece, now based at v
            del x.rot[tip]; x.org[into]=v
            o=x.edge(v,tip,k); x.rot[tip]=[o+1]
            cyc={'cross':[on,into,back,o],'inout':[on,into,o,back],'outin':[on,o,into,back]}[how]
            x.rot[v]=cyc
            kind=rotation([(x.arc[c],c%2==0) for c in cyc],i,k)
            # position on arc i from O
            pos=[]; c=next(c for c in x.rot['O'] if x.arc[c]==i)
            while True:
                w=x.org[c^1]
                if w==('tip',i): break
                pos.append(w[1] if w[2]==i else w[2]); c=next(q for q in x.rot[w] if x.arc[q]==i and q%2==0)
            x.orders[i]=pos; x.orders[k]=x.orders[k]+[i]
            yield i,kind,x

def run(t,u,v,w,strict=True,compare=True):
    n=len(w)+2; A=list(range(0,n,2)); B=list(range(1,n,2))
    if w[0]=='-': A.reverse()
    if w[1]=='-': B.reverse()
    ground=A+B; m=Map(); m.start(0,ground); states=[m]; res=[]
    for k in range(1,n):
        nxt=[]
        for s in states:
            s=s.copy(); s.start(k,ground); todo=[s]
            while todo:
                y=todo.pop()
                if len(y.orders[k])==k: nxt.append(y); continue
                for i,kind,z in moves(y,k):
                    if i==k-1:
                        if kind!=TYPES[t]: continue
                        if compare and k>1:
                            L=z.orders[i]; before=L.index(k-2)<L.index(k); up=ground.index(k-2)<ground.index(k)
                            assert up==(w[k-2]=='+')
                            if (before==up)!=bool((u,v)[k%2]): continue
                    elif strict and kind not in('0123','0321'): continue
                    todo.append(z)
        states=nxt; res.append(len(states))
        for z in states[:50]:                       # Euler check on finished states
            left=set(z.org); f=0
            while left: f+=1; left-=set(z.left_face(next(iter(left))))
            assert len(z.rot)-len(z.org)//2+f==2
    return res

if __name__=='__main__':
    if not __debug__: raise SystemExit('run without -O: the checks are assertions')
    for t in TABLE:
        for u,v in product((0,1),repeat=2):
            w=TABLE[t][2*u+v]; C=run(t,u,v,w); print(t,u,v,w,*C,flush=True)
            assert C[-1]==0 and all(C[:-1]),'a word of the table survives, or the search is vacuous'
    for t in TABLE:                                     # controls: weaker conditions must leave survivors
        free=run(t,0,0,TABLE[t][0],compare=False)
        assert free[-1]>0,'control: agreement bits ignored'
        short=[run(t,u,v,TABLE[t][2*u+v][:-1])[-1] for u,v in product((0,1),repeat=2) if len(TABLE[t][2*u+v])>2]
        assert all(short),'control: shortened words'
        print('control',t,'without agreement bits',*free,'| shortened words',*short,flush=True)
