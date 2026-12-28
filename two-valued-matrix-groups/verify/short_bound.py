"""Checks the steps of the short proof that a group containing H, C and the plane rotations has no faithful action on < 96 points."""
import itertools, numpy as np
X=list(itertools.product((0,1),repeat=4)); ix={x:i for i,x in enumerate(X)}
add=lambda *v: tuple(sum(c)%2 for c in zip(*v)); sc=lambda a,x: tuple(a*c for c in x)
Q=lambda x:(x[0]*x[1]+x[2]*x[3])%2; br=lambda x,y:(x[0]*y[1]+x[1]*y[0]+x[2]*y[3]+x[3]*y[2])%2
h=lambda u,v: np.array([[(-1)**br(v,x) if y==add(x,u) else 0 for y in X] for x in X])
C4=np.array([[(-1)**(br(x,y)+Q(y)) for y in X] for x in X])     # C = C4/4
rot=lambda p,q: (lambda y: add(y,sc(br(y,q),add(p,q)),sc(br(y,p),p)))
I=np.eye(16,dtype=int); assert (C4@C4@C4==64*I).all()
for u in X:
    for v in X: assert (C4@h(u,v)==(-1)**(Q(u)+br(v,u))*h(add(u,v),u)@C4).all()
rots=[(p,q) for p in X for q in X if br(p,q)]
for p,q in rots:
    S=rot(p,q); z=add(sc(Q(add(p,q))^1,q),sc(Q(p)^1,p))
    for y in X:
        assert S(S(S(y)))==y and br(S(y),S(add(y,p)))==br(y,add(y,p)) and Q(S(y))==(Q(y)+br(z,y))%2
        assert br(y,S(y))==(0 if br(y,p)==br(y,q)==0 else 1)
B=lambda w,t:(br(w[1],t[0])+br(t[1],w[0]))%2
for u in X:
    for v in X:
        if any(v) and v!=u and br(u,v)==0:
            good=[(p,q) for p,q in rots if br(u,p)==br(u,q)==0 and br(v,p)==1]
            assert good
            for p,q in good:
                S=rot(p,q); assert S(u)==u and B((add(u,v),u),(S(u),S(v)))==1
print("all steps hold;", len(rots), "rotations")
