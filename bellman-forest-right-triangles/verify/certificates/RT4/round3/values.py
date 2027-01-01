from check import *
for m,n in [('D0',0),('D0',50),('D1',100),('D1',200),('D1',232),('S',0),('S',50),('S',100),('S',200),('S',278)]:
 k=conv(n)/1000
 v=verify(k,m)
 if not n:
    z=xyz(k,bracket(k,m),m,True)
    g=(z['cd']*z['sb']-z['sd']*z['cb'])/(z['cd']*z['cb']+z['sd']*z['sb'])
    w=g;u=g
    for j in range(1,15):
        w=-w*g*g;u+=w/(2*j+1)
    v=2*(z['sd']+u+I(-100,100))
    assert w<I(100) and w>I(-100)
 else:v=v*k/(1+k*k)
 print(m,n,v.l,v.h)
