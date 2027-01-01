from reflect import *
def value(k,v,m,tag):
    a=fun(k,v,m,True)
    if m==5:
        return a['ca']-a['cb'] if tag=='45' else a['cd']-a['ce']
    c,s,q,x,n,X,H,h,cd,sd=[a[j] for j in 'c s q x n X H h cd sd'.split()]
    if m==4:return c*((2*X+k*H)*a['sg']+k*(X+x)*a['cg'])-1
    D=c*x+s*H;mx=-c*D-s*s*X;my=s*D-q*X
    return -mx*sd+(h-my)*cd-1
def cross(j,m):
    tag=str(m)+str(m+1)
    k=I((j-1)*10**6,(j+1)*10**6)
    for b in [5,2*m+1-5]:
        assess(k,b,[tag])
        box,v,der=enc(k,b,True,1 if b==5 else 100)
        sign=1 if b>m else -1
        assert sign*value(Jet(k,1),[Jet(u,d) for u,d in zip(v,der)],b,tag).d>0
        for end in [k.l,k.h]:
            h=I(end);w=enc(h,b)
            assert all(a.l<y.l and y.h<a.h for a,y in zip(box,w))
            assert value(h,w,b,tag)*sign*(1 if end==k.h else -1)>0
        if b==5:
            a=fun(k,v,5,True)
            if m==4:
                t=[a['ce']*a['c']-a['se']*a['s'],a['n']+a['l'],a['ca']]
            else:t=[a['cb'],a['cd']]
            assert (a['X']-a['mx'])*a['cd']-(a['H']-a['my'])*a['sd']>0
        else:
            print(tag,k.l,k.h,t,box)
            assert all(a.l<y.l and y.h<a.h for a,y in zip(box,t))
if __name__=='__main__':
 cross(404206923,4)
 cross(406680923,5)
 for m,l,r in [(4,404000000,404206922),(5,404206924,406680922),(6,406680924,406900000)]:
    print(m,cover(lambda k:assess(k,m),l*10**6,r*10**6,100))
