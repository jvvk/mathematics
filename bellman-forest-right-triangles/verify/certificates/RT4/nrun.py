from ncheck import *
from orders import orders,getrows
from dcheck import test
cuts=[3469502,3567654,3653307,4195069,4250244,4439978,4564164]
def switchN(j,m):
 k=I(m*10**8,(m+1)*10**8)
 for i in [j-1,j]:
    (test if i==5 else testN)(k,i,j)
    v,box,dx=encN(k,i,True,1 if i==j-1 else 16)
    der=crit(Jet(k,1),[Jet(a,b) for a,b in zip(v,dx)],i,j).d
    assert der>0,(j,i,der)
    for end,sign in [(k.l,-1),(k.h,1)]:
        u=I(end);w=encN(u,i)
        assert all(y.l<x.l and x.h<y.h for x,y in zip(w,box))
        assert crit(u,w,i,j)*sign>0
    if i==j-1:
        W=list(v)
        Z=get(k,v,i)
        if j==6:assert dot((Z["y"],Z["h"]),e(Z["D"]))<0
        if j==7:W=[v[0],v[5],v[4],Z['length'],dot(sub(Z['V'],Z['U']),e(Z['A']))]
        if j==8:W=W[:-1]+[Z['u'],v[0],Z['J'],v[-1]]
        if j==9:W=W[:-1]
        if j==11:W+=[v[4]]
        if j==10:W+=[I(0)]
    else:
        assert len(W)==len(box)
        for idx,(x,y) in enumerate(zip(W,box)):
            assert y.l<x.l and x.h<y.h,(j,idx,x,y)
 print('N switch',j,m,flush=True)
if __name__=='__main__':
 for j,m in enumerate(cuts[:-1]):switchN(j+6,m)
 for j in range(350,460,5):
    wt=getrows((j+2.5)/1000)
    print('early',j,wt,cover(lambda k:orders(k,conv(218)/100,wt),j*S//1000,(j+5)*S//1000),flush=True)
 print('extend 5',cover(lambda k:test(k,5),3469500*10**8,cuts[0]*10**8,1000),flush=True)
 for i,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
    print('N',i+6,lo+1,hi,cover(lambda k:testN(k,i+6),(lo+1)*10**8,hi*10**8,1000),flush=True)

