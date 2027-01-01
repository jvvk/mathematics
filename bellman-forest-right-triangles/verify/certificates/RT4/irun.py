from icheck import *
from slope import weights,other
cuts=[456416557,468592032,468981974,473964466,485237014,487251767,507226518,510024200]
def switchI(j,m):
 k=I(m*10**6,(m+1)*10**6)
 for i in [j-1,j]:
    (testN if i==11 else test)(k,i,j)
    v,box,dx=enc(k,i,True,1 if i==j-1 else 16)
    der=crit(Jet(k,1),[Jet(a,b) for a,b in zip(v,dx)],i,j).d
    assert der>0,(j,i,der)
    for end,sign in [(k.l,-1),(k.h,1)]:
        u=I(end);w=enc(u,i)
        assert all(y.l<x.l and x.h<y.h for x,y in zip(w,box))
        assert crit(u,w,i,j)*sign>0
    if i==j-1:
        W=list(v)
        if j==12:
            Z=get(k,v,i);X,Y=add(Z['U2'],(Z['x'],0))
            assert X<0 and Y<0
            W+=[Z['D'][0],Z['P'][0],-Y/(1/Z['s']-1),I(0)]
        if j==16:W[8]=v[4]
    else:
        assert len(W)==len(box)
        for idx,(x,y) in enumerate(zip(W,box)):
            assert y.l<x.l and x.h<y.h,(j,idx,x,y)
 print('I switch',j,m,flush=True)
if __name__=='__main__':
 for j,m in enumerate(cuts[:-1]):switchI(j+12,m)
 for j in range(456,512,2):
    wt=weights((j+1)/1000);k=I(j*S//1000,(j+2)*S//1000)
    other(k,conv(214)*k/(100*(1+k*k)),wt)
    print('early I',j,wt,flush=True)
 print('extend 11',cover(lambda k:testN(k,11),456416400*10**6,cuts[0]*10**6,100),flush=True)
 for i,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
    print('I',i+12,lo+1,hi,cover(lambda k:test(k,i+12),(lo+1)*10**6,hi*10**6,100),flush=True)

