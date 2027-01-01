from over import *
from itertools import product
def check(k,n,r):
 c=1/rt(1+k*k);s=k*c;q=s*c;g=r,rt(1-r*r);t=c,s
 M=rt((1-s)/2),rt((1+s)/2)
 x=(1+n*mul(g,t)[0])/(2*c);X=x-n*r;H=n*g[1];h=(1-q*X-s*s*H)/(c*c)
 pts=[(0,h),(X,H),(-X,H),(x,0),(-x,0)]
 def scores(uv):
    u,v=uv
    return [[(conv(i)*a+conv(j)*b).l for i,j in pts] for a,b in [(q*u+s*s*v,s*s*u-q*v),(-q*u+c*c*v,c*c*u+q*v),(-v,-u)]]
 def tri(a):return [scale(-1,a),mul(t,a),mul((s,-c),a)]
 for i,uv in enumerate([scale(-1,t)]+tri(g)+tri(neg(g))):
    assert sum(max(row) for row in scores(uv))>S,(k,n,r,i)
 for side,idx in [(1,1),(1,2),(-1,0),(-1,1)]:
    w=1/rt(conv(65))
    pairs=[scores(tri((a,side*b))[idx]) for a,b in [mul(M,(8*w,w)),M,mul(M,(8*w,-w))]]
    for pair in (pairs[:2],pairs[1:]):assert any(all(sum(row[j] for row,j in zip(p,o))>S for p in pair) for o in product(range(len(pts)),repeat=3)),(k,n,r,side,idx)
def cover3(box):
 try:check(*box);return 1
 except AssertionError:
    i=np.argmax([(u.h-u.l)*a for u,a in zip(box,[5,1,2])]);z=box[i];m=(z.l+z.h)//2
    if z.h-z.l<10**10:raise
    return sum(cover3(box[:i]+[u]+box[i+1:]) for u in [I(z.l,m),I(m,z.h)])
if __name__=='__main__':
 print(cover3([I(36315*10**10,37151*10**10),I(149*10**12,246*10**12),I(132*10**12,148*10**12)]))
