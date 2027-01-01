from check import *
def sign(k,x,m):
    z=xyz(k,x,m,True)
    if m=='D0':return z['cH']-z['cA']
    q,y,h,c=[z[i] for i in ['q','y','h','c']]
    return (q*(x+y)+h)*z['sA']-(c*c*(x+y)+x)*z['cA']-k*c/(1+c)
def bridge(k):
    for m in ['D0','D1']:
        verify(k,m,True)
        x=bracket(k,m)
        box=I(531*S//1000,532*S//1000)
        assert box.l<x.l and x.h<box.h
        assert xyz(Jet(k,0),Jet(box,1),m).d>0
        dx=-xyz(Jet(k,1),Jet(x,0),m).d/xyz(Jet(k,0),Jet(x,1),m).d
        assert sign(Jet(k,1),Jet(x,dx),m).d*(-1 if m=='D0' else 1)>0
if __name__=='__main__':
 print('bridge',cover(bridge,55*S//1000,56*S//1000))
 for m in ['D0','D1']:
    for j in [55,56]:
        k=conv(j)/1000
        assert sign(k,bracket(k,m),m)*(1 if (j==55)==(m=='D0') else -1)>0
 a=55*S//1000;b=56*S//1000
 for _ in range(23):
    k=I((a+b)//2);v=sign(k,bracket(k,'D0'),'D0')
    if v>0:a=k.l
    else:assert v<0;b=k.l
 print('switch * 10^15',a,b)
