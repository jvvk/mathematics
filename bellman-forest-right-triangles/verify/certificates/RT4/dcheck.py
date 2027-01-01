from direct import *
from verifyover import calc,product
def enc(k,i,*args):
 return calc(k,0,i,*args,run=lambda k,v,s,i:runD(k,v,i),guess=lambda k,s,i:guessD(k,i))
def test(k,i,skip=-10,trial=False):
 v=enc(k,i)
 values=runD(k,v,i,True)
 z,u,ca,c,s,q,t,e0,w,B,F,d,J,length,x,y,h,T,V,L,M,Q,a,b,C,D,H,A,m,K,U,R,G,Y,p,j,Z,d0,v0= [values[key] for key in 'z u ca c s q t e0 w B F d J length x y h T V L M Q a b C D H A m K U R G Y p j Z d0 v0'.split()]
 def chk(cond,key):
    if not cond:
        if trial:print('fail',key,end=', ')
        else:raise AssertionError((key,k))
 def pos(u):return u>0
 chk((skip==2 or z>0) and z<conv(1)/8 and (skip==0 or i<0 or 0<u) and u<conv(1)/10 and 0<ca<1 and m<conv(1)/8,'z')
 chk(ca>conv(7)/10 and ca<conv(8)/10 and C[1]>0 and D[0]>0 and A[0]>s and H[0]>s and B[0]>0 and F[1]>0 and G[1]>0 and w>0,'acute')
 if i<=1:chk(Q[0]>M[0] and Q[1]<M[1],'mono')
 if i==5:chk(m>0,'m')
 chk(p>0 and j>0 and Z>0 and p+s*J+c*j>Z,'mass')
 chk(D[1]>s and C[0]>s and H[1]>s and (skip==5 or i==5 or A[0]>B[0]) and B[1]>0 and Xpos(x,y,h),'angle')
 chk(dot(sub(K,T),e(D))>0 and dot(sub(L,U),e(A))>0,'len')
 if i==-1:
    dc,ds=mul(D,H)
    chk((skip==0 or -dc>s) and dot(sub(K,T),e(D))*(1-dc*s+ds*c)>-dc*c-ds*s,'start')
 if i==5:
    chk((skip==5 or d*w*(1+w)>z) and d>0 and dot(sub(V,U),e(A))>0,'end')
 if i<=0:
    chk(C[0]>R[0] and (skip==1 or R[0]>G[0]) and G[0]>s and R[1]>0,'R0')
    chk(dot(sub(Q,M),e(R))>0,'sw')
 else:
    chk(R[0]>s and R[1]>0,'R')
    if i<4:chk(skip==4 or C[0]>R[0],'CR')
    else:chk((skip==4 or m>u) and dot(sub(Y,K),e(C))>0,'m4')
    if i>=3:chk((skip==3 or d0>0) and v0>0 and G[0]>0,'d0')
    if i<4:chk(dot(sub(Y,M),e(R))>0,'Y')
    if i==1:chk(skip==1 or 1+dot(sub(M,Q),N(R))>1/c,'sw1')
 if i<=2:chk(skip==3 or s*p<2*(c*G[0]-s*G[1]),'p')
 chk(F[0]>0,'F')
 span=gap(*a,*b)/s+(gap(*C,*R) if i<4 else 0)
 qspan=gap(*R,*G)/c if i<=0 else 0
 lspan=gap(*A,*B)
 mass=p+J+j+span+qspan+lspan
 chk(mass<conv(218)/100 and q*mass<1,'bound')
 ex,ey=mul(C,neg(t));fx,fy=mul(R,neg(t))
 hor=H[0]+s*(fy-ey)
 up=F[1]-H[1]+s*(ex-fx)
 negv=F[1]-Z
 chk(hor*hor+up*up<1 and hor*hor+negv*negv<1,'left')
 top=G[1]-D[1]+(s*s*p if i<3 else 0)
 bot=G[1]-(p+s*J+c*j-Z)
 chk(D[0]*D[0]+top*top<1 and D[0]*D[0]+bot*bot<1,'right')
 chk((hor+q*p)*(hor+q*p)+(c*c*p-H[1]+s*(ex-fx))*(c*c*p-H[1]+s*(ex-fx))<1,'full')
 # orientation checks
 def left(P):return -P[0],P[1]
 pts=[T,K,Y,(x,0),(-y,0),left(V),left(add(L,N(A))),left(add(U,scale(1/s,N(A))))]
 if i==5:pts[6]=pts[7]
 def scores(uv):
    X,Y=uv
    return [[(conv(i1)*u1+conv(j1)*v1).l for i1,j1 in pts] for u1,v1 in [(q*X+s*s*Y,s*s*X-q*Y),(-q*X+c*c*Y,c*c*X+q*Y),(-Y,-X)]]
 def tri(a):return [scale(-1,a),mul(t,a),mul((s,-c),a)]
 def isolated(name,w):
    for b1,uv in enumerate(tri(w)):
        chk(sum(max(row) for row in scores(uv))>S,(name,b1))
 if i==0 and skip==0:chk(s*dot(sub(L,U),e(A))>u,'small')
 if i>=0 and skip not in (0,6):isolated('D',D)
 else:
    for uv in tri(D)[1:]:chk(sum(max(row) for row in scores(uv))>S,'D')
 if i==2 and skip==2:
    chk(k>z/(1+w)+d*(w+k*z),'F0')
    for uv in tri(neg(F))[1:]:chk(sum(max(row) for row in scores(uv))>S,'F')
 elif i>=2:isolated('F',neg(F))
 if i>=3:isolated('G',G)
 def band(name,U,V,indices):
    for idx in indices:
        rows=[scores(tri(f)[idx]) for f in [U,V]]
        chk(any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),(name,idx))
 band('left',neg(H),neg(B),[1])
 if i<0:chk(sum(row[j0] for row,j0 in zip(scores(tri(neg(B))[2]),[6,4,0]))>S,'leftP')
 elif i!=5:chk(s*dot(sub(L,U),e(A))*(1+dot(A,B))>A[0]*B[1]-A[1]*B[0],'leftP')
 band('right',C,(G if i<=0 else R),[2])
 if i>=2:band('rightQ',C,R,[1])
 return q*mass
def Xpos(*args):return all(t>0 for t in args)
if __name__=='__main__':
 for j,i in [(23322,0),(24000,0),(24700,0),(24800,1),(26500,1),(29800,1),(29900,2),(31000,2),(32400,2),(32500,3),(33500,3),(34200,3),(34250,4),(34335,4)]:
    print(j,test(conv(j)/100000,i,trial=True))
