"""A local interval where the first M/A crossing is isolated."""
from evaluate import *
def branches2(rule):
    return [Branch((1,1),-1,rule,(),0)]*2
def stationary(A,rule):
    p=Param(A*arb.pi()/180)
    # symmetric-coordinate proposals with a little interval to prove existence
    x={'M':'0.5273446','A':'0.5259936','K':'0.526674'}[rule]
    b=branches2(rule);X=[arb(x,'0.000005'),arb('0','0.00000001')]
    Y,yes=newton(p,b,X)
    assert yes,(rule,X,Y)
    for _ in range(3):Y,_=newton(p,b,Y)
    return valid(p,b,Y),Y
def diff(A):
    return stationary(A,'M')[0]-stationary(A,'A')[0]
def bracket():
 x=Q('4.7962');y=Q('4.79623')
 for _ in range(42):
    a=(x+y)/2
    if diff(a)>0:x=a
    else:y=a
 assert diff(x)>0 and diff(y)<0
 assert x>Q('4.79621277093568988') and y<Q('4.79621277093568990')
 print(x,y,diff(x),diff(y))
 return x,y
def derivative(A,b,Y):
 p=Param(Jet(A*arb.pi()/180,[arb(1)]))
 _,c,s=system(p,b,Y,False)
 return value(p,c,b,s).v[0]
def crossing():
 x,y=bracket()
 A=box('4.79621277','4.79621278')
 p=Param(A*arb.pi()/180)
 ev=Evaluation(p)
 ev.isolate()
 assert len(ev.roots)==3
 costs={};ds={}
 for cost,b,Y in ev.roots:
    letter=b[0].mode
    assert b==branches2(letter)
    costs[letter]=valid(p,b,Y)
    if letter!='K':
        z,X=stationary(A,letter)
        halo=[arb(t.mid(),arb('1e-7')) for t in Y]
        assert all(i.contains_interior(j) for i,j in zip(halo,X))
        assert all(i.contains_interior(j) for i,j in zip(halo,Y))
        assert newton(p,b,halo,1)[1]
        ds[letter]=derivative(A,b,X)
 assert costs['K']>costs['M'] and costs['K']>costs['A']
 assert ds['M']<ds['A']
 assert diff(x)>0 and diff(y)<0
 print('three branches; normalized M-A derivative per radian',ds['M']-ds['A'])
if __name__=='__main__':crossing()
