from collections import defaultdict

def surface(edges, rows, signs, hub=None):
    # Use half-edges (wire, segment index, end). Reverse and turn clockwise.
    at=defaultdict(list)
    for i,(a,b) in edges.items():
        at[a].append((i,0,0))
        at[b].append((i,len(rows[i]),1))
    if hub:
        at[0].sort(key=lambda d:hub.index(d[0]))
    for (i,j),sgn in signs.items():
        a,b=rows[i].index(j),rows[j].index(i)
        f,g=(j,b+1,0),(j,b,1)
        if sgn<0:f,g=g,f
        at[i,j]=[(i,a+1,0),f,(i,a,1),g]
    pred={d:r[k-1] for r in at.values() for k,d in enumerate(r)}
    assert len(pred)==2*sum(len(row)+1 for row in rows.values())
    face={}
    n=0
    for d in pred:
        if d in face:continue
        t=d
        while t not in face:
            face[t]=n
            i,k,l=t
            t=pred[i,k,1-l]
        assert t==d
        n+=1
    return len(at)-len(pred)//2+n,face

def subset(E,R,S,ids,hub=None):
    return surface({i:E[i] for i in ids},{i:[j for j in R[i] if j in ids] for i in ids},
                   {e:s for e,s in S.items() if set(e)<=set(ids)},hub)
