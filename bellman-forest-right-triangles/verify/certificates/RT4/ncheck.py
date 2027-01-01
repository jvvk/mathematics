from middle import *
from verifyover import calc,product
def encN(k,i,*args):
 run,guess=(runN,guessN) if i>=7 else (runD,guessD)
 return calc(k,0,i,*args,run=lambda k,v,s,i:run(k,v,i),guess=lambda k,s,i:guess(k,i))
def get(k,v,i):return (runN if i>=7 else runD)(k,v,i,True)
def crit(k,v,i,r):
 Z=get(k,v,i)
 D,F,c,s,m,H,p,q=[Z[j] for j in 'D F c s m H p q'.split()]
 if r==6:
    if i==5:return 1-dot(sub(Z['K'],(-Z['y'],0)),N(D))
    return Z['start'][0]-D[0]
 if r==7:return -s-mul(D,F)[0] if i==6 else Z['u']
 if r==8:return Z['u']-s*Z['l2'] if i==7 else Z['X'][0]-Z['X1'][0]
 if r==9:return Z['C'][0]-Z['a'][0]
 if r==11:return D[0]-Z['start'][0] if i==10 else Z['v2']-Z['u']
 if r==12:return 1-c*dot(sub(Z['Y'],(-Z['y'],-k*Z['length'])),N(Z['G']))
 if r==10:return (H[0]+q*p)*(H[0]+q*p)+(c*c*p-H[1])*(c*c*p-H[1])-1 if i==9 else Z['rho']
def testN(k,i,skip=0,trial=False):
 v=encN(k,i)
 Z0=get(k,v,i)
 z,c,s,q,t,e0,F,J,x,y,h,T,V,a,b,C,D,H,A,m,K,U,G,Y,p,j,Z,d0,v0,start= [Z0[key] for key in 'z c s q t e0 F J x y h T V a b C D H A m K U G Y p j Z d0 v0 start'.split()]
 def chk(cond,key):
    if not cond:
        if trial:print('fail',key,end=', ')
        else:raise AssertionError((key,k))
 W=-s,c
 base=(-y,0)
 if i==6:
    I=F;u1=Z0['u'];X1=D;X=D
    chk(skip==7 or mul(F,D)[0]>-s,'W')
    w=mul(W,neg(mul(F,D)))
    chk(dot(sub(K,base),e(D))*(1+w[0])>w[1],'slack')
    chk(dot(sub(V,U),e(A))>0 and Z0['d']>0,'term')
    chk(dot(sub(K,base),e(D))>0,'len')
 else:
    I,P,aa,X,X1,u,u1,K0,l2,U2=[Z0[jj] for jj in 'I P aa X X1 u u1 K0 l2 U2'.split()]
    chk((skip==7 or u>0) and u<conv(1)/20 and l2>0,'u')
    chk(F[0]<s and F[0]>0 and I[0]>0 and I[1]>0 and P[0]>0 and aa[1]>0,'bottom')
    if i==7:
        chk(dot(sub(K,K0),e(X))>0 and Z0['l']>0,'central')
        chk(skip==8 or s*l2>u,'gap')
    else:chk(skip==8 or X[0]>X1[0],'X')
    if i>=9:chk(skip==9 or C[0]>a[0],'CA')
 chk(start[0]>0 and start[1]>s and D[0]>0 and D[1]>0 and (skip in (6,11) or i>=11 or start[0]>D[0]),'start')
 chk((skip==9 or i>=9 or u1>0) and u1<conv(1)/10 and m>u1 and dot(sub(Y,K),e(C))>0,'m')
 chk(A[0]>s and H[0]>s and H[1]>s and C[1]>s and C[0]>s and a[0]>0 and a[1]>0 and b[0]>0 and b[1]>0,'top')
 chk(d0>0 and v0>0 and z>0 and G[0]>0 and G[1]>0 and J>0 and p>0 and j>0 and Z>0 and x>0 and y>0 and h>0,'mass')
 span=gap(*start,*D)+gap(*a,*b)/s+gap(*X,*X1)
 if i>=7:span+=gap(*P,*aa)/s
 mass=p+J+j+span
 chk(mass<conv(218)/100 and q*mass<1,'bound')
 hor=H[0];up=I[1]-H[1]+s*Z0['I1'];lower=I[1]-Z+s*Z0['I1']
 chk(hor*hor+up*up<1 and hor*hor+lower*lower<1,'left')
 top=G[1]-start[1]
 chk(start[0]*start[0]+top*top<1,'right')
 chk(skip==10 or i>=10 or (hor+q*p)*(hor+q*p)+(c*c*p-H[1])*(c*c*p-H[1])<1,'full')
 def left(P):return -P[0],P[1]
 pts=[T,K,Y,(x,0),base,left(V)]
 if i<11:pts.append(add(base,N(start)))
 if i>=10:
    pts.append(Z0['Tr'])
    top0=Z0['top']
    chk((skip==10 or Z0['rho']>0) and 0<top0[1]<s and top0[0]>0,'rho')
 if i>=11:chk((skip==11 or Z0['v2']>u) and dot(sub(K0,Z0['Tr']),e(D))>0,'K0')
 if i<9:pts.append(left(add(U,scale(1/s,N(H)))))
 if i>=7:pts.extend([K0,left(add(U2,scale(1/s,N(F))))])
 def scores(uv):
    xx,yy=uv
    return [[(conv(i1)*u1+conv(j1)*v1).l for i1,j1 in pts] for u1,v1 in [(q*xx+s*s*yy,s*s*xx-q*yy),(-q*xx+c*c*yy,c*c*xx+q*yy),(-yy,-xx)]]
 def tri(a):return [scale(-1,a),mul(t,a),mul((s,-c),a)]
 def band(name,U,V,indices):
    for idx in indices:
        rows=[scores(tri(f)[idx]) for f in [U,V]]
        chk(any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),(name,idx))
 if i==11:
    vec=add(U2,(x,0))
    chk(skip==12 or dot(vec,vec)<(1/s-1)*(1/s-1),'bot')
    band('bot',neg(F),neg(I),[1])
 else:band('bot',neg(F),neg(I),[0,1])
 if i>=9:chk(dot(sub(Y,K),e(C))*(1+dot(a,C))>mul(a,neg(C))[1],'side')
 band('top',neg(H),neg(A),[0,1] if i>=9 else [1])
 if i<9:
    L=(s*s*y-c*c*x,-q*(x+y))
    chk(dot(sub(V,L),N(A))>1 and dot(sub(L,U),e(A))>0,'L')
 band('initial',start,D,[1,2])
 if i>=7:band('mid',X,X1,[1,2])
 band('C',C,C,[1,2])
 band('G',G,G,[0,1,2])
 if i>=10:band('cap',top0,top0,[0,1,2])
 return q*mass
if __name__=='__main__':
 for i,grid in [(6,[.347,.356]),(7,[.357,.36,.365,.36533]),(8,[.366,.38,.4,.41,.419]),(9,[.42,.422,.425])]:
    for k in grid:print(i,k,testN(I(round(S*k)),i,trial=True))
 for r,l,h in [(6,.34695,.347),(7,.356,.357),(8,.365,.366),(9,.419,.42),(10,.425,.426)]:
    for i in [r-1,r]:
        if i<10:print(i,brentq(lambda k:crit(k,(guessD if i<=6 else guessN)(k,i),i,r),l,h,xtol=1e-14))

