from reflect import *
def parameter(k,v,m,i):
    a=fun(k,v,m,True)
    if m==0:return a['K']
    if m==1 and i:return a['n']
    if m==1:return 2*a['c']*a['x']+a['n']*a['u']-1
    if m==2 and i:return a['J']
    if m==2:return a['ca']-a['cb']
    if m==3:return (a['mx']-a['lx'])*a['sb']+(a['my']-a['ly'])*a['cb']
    if m==6:return 1-a['cd']-a['q']*a['p']
    if m==7:return a['z']
def change(m,lo,hi):
    k=I(lo,hi)
    check=[]
    for i in [0,1]:
        b=m+i
        assess(k,b,[{0:('K','n'),1:('e','J'),2:('ab','ab'),6:('z','z')}[m][i]])
        box,v,der=enc(k,b,True)
        if b==1:assert (2*fun(k,v,b,True)['c']*fun(k,v,b,True)['x']+v[1]*v[0]>1) if i else v[1]>0
        if b==2:assert (fun(k,v,b,True)['ca']>fun(k,v,b,True)['cb']) if i else fun(k,v,b,True)['J']>0
        if b==3:
            a=fun(k,v,b,True)
            assert (a['mx']-a['lx'])*a['sd']+(a['my']-a['ly'])*a['cd']>0
        if b>=6:assert fun(k,v,b,True)['J']>0
        dx=parameter(Jet(k,1),[Jet(u,d) for u,d in zip(v,der)],b,i).d
        assert dx*(2*i-1)>0,(b,dx)
        for end in [lo,hi]:
            h=I(end)
            z=enc(h,b)
            assert all(a.l<w.l and w.h<a.h for a,w in zip(box,z))
            assert parameter(h,z,b,i)*(2*i-1)*(1 if end==hi else -1)>0
        check.append((v,box))
    v=check[0][0];box=check[1][1]
    if m==0:v=v+[conv(0)]
    if m==1 or m==6:v=v[:1]
    if m==2:v=v+[fun(k,v,m,True)['n']]
    assert all(a.l<w.l and w.h<a.h for a,w in zip(box,v)),(m,v,box)
    print('transition',m,lo,hi,flush=True)
cases=[(0,27827583),(1,28625583),(2,34719009),(6,46789913)]
if __name__=='__main__':
 for m,j in cases:change(m,(j-1)*10**7,(j+1)*10**7)
