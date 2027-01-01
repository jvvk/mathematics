from runover import *
from orders import orders,getrows
def crit(k,v,m,j):
 if (m,j) in [(3,0),(1,0)]:return v[0]
 if m==1:
    Z=run(k,v,1,m,True)
    return v[8]*Z['C0'][0]-Z['C0'][1]
 if m==0:return k/rt(1+k*k)*v[4+j]-v[0]
 return v[0]-v[8]
def trans(sig,j,lo):
 k=I(lo*10**8,(lo+1)*10**8)
 m,M=[(1,3),(1,0),(0,2)][j]
 def check(m,skip,direction,fac):
    test(k,sig,m,skip)
    v,box,dx=calc(k,sig,m,True,fac)
    assert crit(Jet(k,1),[Jet(a,b) for a,b in zip(v,dx)],m,j).d*(sig*direction)>0
    for end,sign in [(k.l,-1),(k.h,1)]:
        u=I(end);w=calc(u,sig,m)
        assert all(y.l<x.l and x.h<y.h for x,y in zip(w,box))
        assert crit(u,w,m,j)*(sig*direction*sign)>0
    return v,box
 v,_=check(m,0 if j==0 else 1,1 if j==0 else -1,1)
 _,box=check(M,1 if j==0 else 0,-1 if j==0 else 1,10)
 if j==0:W=[I(0),*v[1:5],I(0),I(0),v[6],*v[8:]]
 if j==1:W=[*v[:7],v[7]+v[9]]
 if j==2:
    Z=run(k,v,sig,0,True)
    b,c=Z['B0'],Z['C0']
    W=[*v[:6],v[6]-v[0],v[7],v[0],sig*b[1]/b[0],sig*c[1]/c[0],v[0]]
 assert len(W)==len(box)
 for i,(x,y) in enumerate(zip(W,box)):
    assert y.l<x.l and x.h<y.h,(i,x,y)
 print('switch',sig,j,lo)
if __name__=='__main__':
 for sig,end,ls in [(1,3527400,[3527468,3604718,3613042]),(-1,3802600,[3802561,3754944,3731029])]:
    print('outer',sig,cover(lambda k:test(k,sig,3),min(end,ls[0]+1)*10**8,max(end,ls[0])*10**8))
    for j,l in enumerate(ls):trans(sig,j,l)
 for j in range(350,385,5):
    rows=getrows((j+2.5)/1000)
    print('early',j,rows,cover(lambda k:orders(k,conv(218)/100,rows),j*S//1000,(j+5)*S//1000))

