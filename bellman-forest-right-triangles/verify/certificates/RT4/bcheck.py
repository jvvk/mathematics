from bridge4 import *
from icheck import enc,test,calc,product,runI
from ucheck import checkU,encU,fun
def encB(k,*args):
 return calc(k,0,19,*args,run=lambda k,v,s,i:runB(k,v,i),guess=lambda k,s,i:guessB(k,i))
def checkB(k,skip=0):
 v=encB(k);Z0=runB(k,v,19,True)
 z,m,d0,ci,u,rho=v
 t,G,I,F,Y,s,c,x,y,Tr,T,V,top,A,C,J,p,j,q,B,H,start,v0,b,d=[Z0[m] for m in 't G I F Y s c x y Tr T V top A C J p j q B H start v0 b d'.split()]
 assert (skip==19 or u>0) and u<conv(1)/100 and c*d0>u and m>0 and z>0 and rho>0
 assert 0<top[1]<s and top[0]>0 and A[0]>s and A[1]>s and 0<F[0]<s and F[1]>0
 assert (skip==20 or F[0]>B[0]) and B[0]>0 and B[1]>0 and ci>0 and I[1]>s
 assert G[0]>0 and G[1]>0 and H[0]>0 and H[1]>0 and C[0]>s and C[1]>s and v0>0
 assert b[0]>0 and d[0]>0 and b[1]>0 and d[1]>0 and x>0 and y>0 and T[1]>0
 assert dot(sub(Y,Tr),e(C))>0 and dot(sub((y,0),sub(start,(x,0))),e(I))>0
 span=gap(*F,*B)+gap(*b,*d)/c
 mass=p+J+j+span
 assert mass<conv(214)/100
 assert c+gap(*b,*d)/2<1
 assert A[0]*A[0]+(I[1]-A[1])*(I[1]-A[1])<1
 pos=G[1]-C[1]+c*span
 assert C[0]*C[0]+pos*pos<1 and C[0]*C[0]+s*s*span*span<1
 pts=[T,Tr,Y,(-y,0),(x,0),(-V[0],V[1]),(x-start[0],start[1])]
 def scores(uv):
    xx,yy=uv
    return [[(conv(i1)*u1+conv(j1)*v1).l for i1,j1 in pts] for u1,v1 in [(q*xx+s*s*yy,s*s*xx-q*yy),(-q*xx+c*c*yy,c*c*xx+q*yy),(-yy,-xx)]]
 def tri(a):return [scale(-1,a),mul(t,a),mul((s,-c),a)]
 def band(name,U,V,indices):
    for idx in indices:
        rows=[scores(tri(f)[idx]) for f in [U,V]]
        assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),(name,idx,k)
 band('bot',neg(F),neg(B),[1,2])
 band('I',neg(I),neg(I),[1,2])
 band('A',neg(A),neg(A),[0,1,2])
 band('main',C,C,[0,1,2])
 band('G',G,H,[0,2])
 band('cap',top,top,[0,1,2])
 return q*mass
def crit(k,v,i,j):
 if i==18:
    a=runI(k,v,i,True)
    return -mul(mul(a['t'],a['G']),a['I'])[1]
 if i==19:
    a=runB(k,v,i,True)
    return a['u'] if j==19 else a['B'][0]-a['F'][0]
 a=fun(k,v,2,True)
 return 2*(a['c']*a['C']-a['s']*a['S2'])-a['J']
def switch(k,j):
 for i in [j-1,j]:
    if i==18:fn=lambda k,*x:enc(k,18,*x);test(k,18,19)
    if i==19:fn=encB;checkB(k,j)
    if i==20:fn=lambda k,*x:encU(k,2,*x);checkU(k,2,20)
    v,box,dx=fn(k,True,16 if i==j==19 else 1)
    der=crit(Jet(k,1),[Jet(a,b) for a,b in zip(v,dx)],i,j).d
    assert der>0,(j,i,der)
    for end,sign in [(k.l,-1),(k.h,1)]:
        u=I(end);w=fn(u)
        assert all(y.l<x.l and x.h<y.h for x,y in zip(w,box))
        assert crit(u,w,i,j)*sign>0
    if i==18:
        a=runI(k,v,i,True)
        W=[*v[:3],a['I'][0],I(0),v[7]]
    if i==19 and j==19:
        for idx,(x,y) in enumerate(zip(W,box)):assert y.l<x.l and x.h<y.h,(idx,x,y)
    if i==19 and j==20:
        a=runB(k,v,i,True);w=[a['top'][1],a['G'][0],a['J']]
    if i==20:
        X=list(v)
        for r,h in zip([0,1,7],w):X[r]=I(min(v[r].l,h.l),max(v[r].h,h.h))
        def col(j):
            u=fun(Jet(k),[Jet(x,int(i==j)) for i,x in enumerate(X)],2)
            return [u[i].d for i in [0,1,6]]
        (a,b,c),(d,e,f),(g,h,l)=[col(j) for j in [0,1,7]]
        det=a*(e*l-f*h)-d*(b*l-c*h)+g*(b*f-c*e)
        assert det.l*det.h>0
 print('bridge switch',j,k.l,k.h,flush=True)
if __name__=='__main__':
 k=I(5100242134*10**5,5100242136*10**5)
 w=I(5112915219*10**5,5112915222*10**5)
 switch(k,19);switch(w,20)
 print('extend 18',cover(lambda k:test(k,18),510024200*10**6,k.l,100),flush=True)
 print('bridge',cover(checkB,k.h,w.l,100),flush=True)
 print('extend upper',cover(lambda k:checkU(k,2),w.h,511291530*10**6,100),flush=True)

