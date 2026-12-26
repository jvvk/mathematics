from itertools import combinations
from collections import Counter
def counts(n, edges):
    c=Counter()
    for mask in range(1<<len(edges)):
        sets={0}
        for i,(v,w) in enumerate(edges):
            if mask>>i&1:
                b=1<<v|1<<w
                sets|={s|b for s in sets if not s&b}
        c[max(s.bit_count() for s in sets)//2]+=1
    return [c[i] for i in range(max(c)+1)]
def tree(children):
    e=[(0,i) for i in range(1,len(children)+1)]
    n=len(e)+1
    for i,d in enumerate(children,1):
        e.extend((i,n+j) for j in range(d))
        n+=d
    return n,e
if __name__=='__main__':
    for children in [[1,1],[1,1,1],[1,1,1,1],[2,2,2,2],[3,3,3,3],[0,1,2,3]]:
        n,e=tree(children)
        print(children,counts(n,e),counts(n,[t for t in e if 0 not in t]))
