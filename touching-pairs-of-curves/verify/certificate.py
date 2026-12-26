"""All-length proof for the binary-string construction. Python 3, standard library."""
import json, sys
from itertools import combinations, product
from collections import deque

P = list(combinations(range(4),2))
Q = list(combinations(range(4),3))
BASE = dict(zip('000 001 002 011 021 100 102 110 111 112 120 122 200 201 202 211 221'.split(),
                '001 100 001 100 100 001 001 111 111 111 110 011 001 100 001 100 100'.split()))
# Each row gives successors on symbols 1,...,6. A dot is a dead state.
# States start at s. Symbols 0 and 7 do nothing. Accepting state is Y.
AUT = [
    dict(s='g.....',g='a....b',a='ae...b',b='a.e..b',e='.e..Y.',Y='.e..Y.'), # 1[16]*(12|63)[25]*5
    dict(s='..g...',g='..ab..',a='..abe.',b='e.ab..',e='e....Y',Y='e....Y'), # 3[34]*(35|41)[16]*6
    dict(s='..a...',a='....e.',e='.e..Y.',Y='.e..Y.')]           # 35[25]*5
SPECIAL = [('100','110'),('111','000'),('120','011')]

def triple_step(states,x):
    if x in (0,7): return states
    return ''.join(M.get(s,'......')[x-1] for M,s in zip(AUT,states))

def step(state,bits):
    pairs,triples = state
    new = ''
    for (i,j),old in zip(P,pairs):
        a,b = bits[i],bits[j]
        if a==b: new += old
        elif old=='-':
            if a>b: return None
            new += '2'
        else: new += str(a)
    return new,tuple(triple_step(s,4*bits[i]+2*bits[j]+bits[k])
                     for s,(i,j,k) in zip(triples,Q))

def orders(state):
    pairs,triples = state
    T = dict(zip(P,pairs))
    ranks = [{j:0 for j in range(4) if j!=i} for i in range(4)]
    for (i,j,k),states in zip(Q,triples):
        p = T[i,j]+T[i,k]+T[j,k]
        c = BASE[p]
        for s,(q,val) in zip(states,SPECIAL):
            if p==q and s=='Y': c=val
        for a,b,f,x in [(i,j,k,c[0]),(j,i,k,c[1]),(k,i,j,c[2])]:
            ranks[a][f if x=='1' else b] += 1
    for r in ranks: assert sorted(r.values())==[0,1,2],state
    return tuple(tuple(sorted(r,key=r.get)) for r in ranks)

def face_count(pairs,O):
    turn,flip = {},{}
    def vertex(L):
        turn.update(zip(L,L[1:]+L[:1]))
    vertex([('O',i) for i in range(4)])
    for i,L in enumerate(O):
        p = ('O',i)
        for j in L:
            q = (i,j,'in')
            flip[p],flip[q] = q,p
            p = (i,j,'out')
        q = ('end',i)
        flip[p],flip[q] = q,p
        vertex([q])
    for (a,b),t in zip(P,pairs):
        D = [(a,b,'in'),(b,a,'in'),(a,b,'out'),(b,a,'out')]
        vertex([D[int(h)] for h in ['0123','0321','0132'][int(t)]])
    assert len(turn)==len(flip)==32
    faces = 0
    while turn:
        p = next(iter(turn))
        faces += 1
        while p in turn: p = flip[turn.pop(p)]
    return faces

def verify():
    start = ('-'*6, ('sss',)*4)
    seen = {start}
    queue = deque([(start,0)])
    distinct = 0
    diagrams = set()
    while queue:
        state,d = queue.popleft()
        if '-' not in state[0]:
            distinct += 1
            O = orders(state)
            assert face_count(state[0],O)==7, state
            diagrams.add((state[0],O))
        for bits in product(range(2),repeat=4):
            nxt = step(state,bits)
            if nxt is not None and nxt not in seen:
                seen.add(nxt)
                queue.append((nxt,d+1))
    print('reachable states',len(seen))
    print('maximum shortest length',d)
    print('states with four distinct strings',distinct)
    print('distinct diagrams',len(diagrams))
    print('all orders transitive, all face counts 7')
    assert (len(seen), d, distinct, len(diagrams)) == (445, 6, 366, 246)
    if len(sys.argv) > 1:
        json.dump(sorted([p, [list(o) for o in O]] for p, O in diagrams), open(sys.argv[1], 'w'))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    verify()
