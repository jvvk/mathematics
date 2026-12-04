import json, sys
from collections import Counter
import independent_check as q

def invcol(g,y,end=None):
    final=end is None
    if final: end=max(i for i,r in enumerate(g) if r[y+1]=='r')
    x=max(i for i in range(end) if g[i][y]=='r')
    h=[list(r) for r in g]
    h[x][y]='.'; h[x][y+1]={'j':'|','-':'r'}[g[x][y+1]]
    for z in range(x+1,end):
        left,right=g[z][y:y+2]
        if right in 'rj': h[z][y]=right; h[z][y+1]='+' if right=='r' else '|'
        elif right in '|+': pass
        else: h[z][y]='.' if left=='|' else '-'; h[z][y+1]='|' if right=='.' else '+'
    h[end][y]='r' if final or g[end][y]=='|' else '-'
    h[end][y+1]='+' if final else 'j'
    return tuple(''.join(r) for r in h),x,end

def invsym(g,y,end=None):
    h,x,stop=invcol(g,y,end)
    b,x2,stop2=invcol(q.transpose(h),y,end)
    assert (x,stop)==(x2,stop2)
    return b,x

def inverse_step(g,pop):
    a,r=pop; y=a-1
    g,x=invsym(g,y)
    while x!=2*r-2:
        while True:
            L=y
            while L>0 and L-1!=x and g[x][L-1]=='.': L-=1
            if x<y and L==x+1: x,y=x+1,x
            else: break
        y=L-1
        g,x=invsym(g,y,x)
    return g

def general(n):
    C=Counter(); witness=None
    for g in q.grids(n,False):
        p,red,_=q.trace(g)
        C['ASMs']+=1
        if not red: continue
        C['reduced_BPD']+=1
        for x in range(n):
            for y in range(n-1):
                if g[x][y]!='.': continue
                if g[x][y+1]=='.':
                    C['blanks_with_blank_right']+=1
                    if witness is None: witness={'grid':g,'permutation':p,'mark':[x+1,y+1]}
                    continue
                h,end,f=q.colmove(g,x,y)
                w,reduced,_=q.trace(h)
                assert reduced
                expected=list(p)
                if f: expected[y],expected[y+1]=expected[y+1],expected[y]
                assert w==tuple(expected)
                back,bx,bend=invcol(h,y,None if f else end)
                assert back==g and bx==x and bend==end
                C['column_moves_and_inverses']+=1
                if not f and g[end][y]=='r': C['r_bottom_nonfinal']+=1
    print(json.dumps({'general_n':n,**C,'Lemma_A_literal_counterexample':witness}),flush=True)

def fullinverse(n):
    count=0; steps=0; wrong_row_note=None
    for g in q.grids(n):
        p,red,_=q.trace(g)
        if not red: continue
        count+=1; cur=g
        while any(cur[i][j]=='.' for i in range(n) for j in range(n) if i!=j):
            nxt,pop,records=q.step(cur)
            assert inverse_step(nxt,pop)==cur
            if wrong_row_note is None:
                x,end,y,f=records[0]
                h,_,_=q.colmove(cur,x,y)
                wrong_row_note={'before_row':cur[x],'after_first_column_row':h[x],'row':x+1,'mark_column':y+1}
            cur=nxt; steps+=1
    print(json.dumps({'inverse_n':n,'BPD':count,'full_steps_reconstructed':steps,'row_note_counterexample':wrong_row_note}),flush=True)

if __name__=='__main__':
    mode=sys.argv[1]
    for n in map(int,sys.argv[2:]): (general if mode=='general' else fullinverse)(n)
