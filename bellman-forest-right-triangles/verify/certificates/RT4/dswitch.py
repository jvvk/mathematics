from drun import *
def crit(k,v,i,j):
 if i==-1:
    Z=runD(k,v,i,True)
    return mul(Z['D'],Z['H'])[0]+Z['s']
 if i==5:
    Z=runD(k,v,i,True)
    return Z['d']*Z['w']*(1+Z['w'])-v[0]
 return critical(k,v,i,j)
def switchD(j,m):
 k=I(m*10**8,(m+1)*10**8)
 for i in [j-1,j]:
    test(k,i,j)
    v,box,dx=enc(k,i,True,1 if i==j-1 else 16)
    assert crit(Jet(k,1),[Jet(a,b) for a,b in zip(v,dx)],i,j).d>0,(j,i)
    for end,sign in [(k.l,-1),(k.h,1)]:
        u=I(end);w=enc(u,i)
        assert all(y.l<x.l and x.h<y.h for x,y in zip(w,box))
        assert crit(u,w,i,j)*sign>0
    if i==j-1:
        W=list(v)
        Z=runD(k,v,i,True)
        if j==0:W[1]=I(0)
        if j==2:W[0]=I(0)
        if j==3:W+=[Z['s']*Z['p']/2,I(0)]
        if j==4:W+=[W[1]]
        if j==5:W+=[Z['d']]
    else:
        assert len(W)==len(box)
        for c,(x,y) in enumerate(zip(W,box)):
            assert y.l<x.l and x.h<y.h,(j,c,x,y)
 print('D switch',j,m)
if __name__=='__main__':
 for j,m in enumerate(brackets):switchD(j,m)
