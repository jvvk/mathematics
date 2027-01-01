from insert import *
from verifyover import calc,product
from ncheck import encN,get,testN
def enc(k,i,*args):
 if i==11:return encN(k,11,*args)
 return calc(k,0,i,*args,run=lambda k,v,s,i:runI(k,v,i),guess=lambda k,s,i:guessI(k,i))
def crit(k,v,i,j):
 if i==11:
    z=get(k,v,i);h=add(z['U2'],(z['x'],0));d=1/z['s']-1
    return dot(h,h)-d*d
 z=runI(k,v,i,True)
 P,L,D,s,dfirst,X,C,u=[z[a] for a in 'P L D s dfirst X C u'.split()]
 if j==12:return z['eps']
 if j==13:
    if i==13:return dot(sub(z['K1'],z['K0']),e(z['Zr']))
    w=mul(L,neg(P))
    return (1-s*dfirst[0])*w[1]-s*dfirst[1]*(1+w[0])
 if j==14:
    if i==14:return z['Zr'][0]-z['Z2'][0]
    return (1-s)*dfirst[1]/(1+dfirst[0])-s*dot(add(z['U2'],(z['x'],0)),e(z['r2']))
 if j==15:return P[0]-D[0]
 if j==16:return C[0]-X[0] if i==15 else z['v2']-u
 if j==17:return -u if i==16 else u
 if j==18:return C[0]-D[0] if i==17 else dot(sub(z['Tr'],z['K0']),N(D))
def test(k,i,skip=0):
 v=enc(k,i)
 z0=runI(k,v,i,True)
 z,m,d0,length,u,z2,J,rho,v2,cd,cp,cb,eps=v
 t,c,s,q,G,I,F,Y,x,y,D,X,K0,Tr,T,V,K,O,top,A,C,r1,r2,U2,p,j,W,a,P,Zr,Z2,L,R,aa,Z,dfirst,v0=[z0[m] for m in 't c s q G I F Y x y D X K0 Tr T V K base top A C r1 r2 U2 p j W a P Zr Z2 L R aa Z dfirst v0'.split()]
 assert min(x.l,y.l,m.l,d0.l,z.l,z2.l,J.l,rho.l,v2.l,v0.l,j.l,Z.l,T[1].l)>0
 assert (skip==12 or eps>0) and eps<conv(1)/8 and (skip==17 or u>0) and u<conv(1)/10
 assert 0<top[1]<s and top[0]>0 and A[0]>s and A[1]>s and 0<F[0]<s and F[1]>0
 assert 0<r2[0]<s and 0<r1[0]<s and r1[1]>0 and r2[1]>0 and cb>0 and I[0]>0 and I[1]>0
 assert D[1]>s and cd>0 and cp>0 and P[1]>s and C[0]>s and C[1]>s and G[0]>0 and G[1]>0
 assert skip==19 or mul(mul(t,G),r2)[1]>0
 assert 0<L[0]<1 and L[1]>s and 0<R[0]<1 and R[1]>s and aa[0]>s and aa[1]>s
 if i==18:assert dot(sub(Y,Tr),e(C))>0 and dot(sub(Tr,z0["Be"]),N(P))+s>1
 else:assert dot(sub(K0,Tr),e(D))>0
 if i<15:
    assert (skip==15 or dfirst[1]>0) and dfirst[1]<conv(1)/10 and dfirst[0]>0
    assert v2*(1+dfirst[0])>dfirst[1]
 else:
    assert skip==15 or P[0]>D[0]
    assert i==18 or dot(sub(K0,Tr),e(D))*(1+dot(P,D))>(1-s)*mul(D,neg(P))[1]
 if i<16:
    assert (skip==16 or X[0]>C[0]) and X[1]>s and dot(sub(Y,K),e(C))>0
 if i==12:
    assert F[0]>r1[0] and r2[0]>I[0]
    assert skip==13 or crit(k,v,i,13)<0
 else:
    K1=z0['K1']
    assert Zr[0]>s and Zr[1]>s and Z2[0]>s and Z2[1]>s
    if i<=16:assert skip==17 or dot(Z2,R)>0
    if i==13:
        assert (skip==13 or dot(sub(K1,K0),e(Zr))>0)
        assert skip==14 or crit(k,v,i,14)<0
        assert dot(add(z0['U3'],(x,0)),e(r1))<0
    if 14<=i<=17:assert skip in (14,18) or Zr[0]>Z2[0]
    if i==18:assert skip==18 or dot(sub(Tr,K0),N(D))>0
    if i==16:assert skip==16 or v2>u
    if i>=16:assert dot(sub(Y,K1),e(C))>0
    if i>=17:assert dot(sub(Y,K1),e(C))>(1-s)*u
 span=gap(*r1,*r2)
 if i<15:span+=gap(*P,*L)/s
 if i<=16:span+=gap(*R,*aa)/s
 if i<=15:span+=gap(*X,*C)
 if 14<=i<18:span+=(1-s)*gap(*Zr,*Z2)
 mass=p+J+j+span
 assert mass<conv(214)/100
 assert A[0]*A[0]+(I[1]-A[1])*(I[1]-A[1])<1 and A[0]*A[0]+(I[1]-Z)*(I[1]-Z)<1
 pos=G[1]-D[1]+c*gap(*r1,*r2)
 assert D[0]*D[0]+pos*pos<1 and D[0]*D[0]+s*s*gap(*r1,*r2)*gap(*r1,*r2)<1
 pts=[T,Tr,Y,O,(x,0),(-V[0],V[1])]
 if i<=17:pts.append(K0)
 if i<=15:pts.append(K)
 if 13<=i<=17:pts.append(K1)
 def scores(uv):
    xx,yy=uv
    return [[(conv(i1)*u1+conv(j1)*v1).l for i1,j1 in pts] for u1,v1 in [(q*xx+s*s*yy,s*s*xx-q*yy),(-q*xx+c*c*yy,c*c*xx+q*yy),(-yy,-xx)]]
 def tri(a):return [scale(-1,a),mul(t,a),mul((s,-c),a)]
 def band(name,U,V,indices):
    for idx in indices:
        rows=[scores(tri(f)[idx]) for f in [U,V]]
        assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in rows) for o in product(range(len(pts)),repeat=3)),(name,idx,k)
 band('bot',neg(F),neg(I),[1])
 band('A',neg(A),neg(A),[0,1,2])
 band('main',D,C,[1,2])
 band('G',G,G,[0,2] if i==18 else [0,1,2])
 band('cap',top,top,[0,1,2])
 return q*mass
if __name__=='__main__':
 for i,kk in [(12,.4565),(12,.468),(13,.4688),(14,.471),(15,.48),(16,.486),(17,.5),(18,.509)]:
    for w in [2.e-5,1.e-6,0]:
        try:print(i,kk,w,test(I(round(kk*S),round((kk+w)*S)),i));break
        except Exception as exc:print(i,kk,w,exc)

