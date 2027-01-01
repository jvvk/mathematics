from form import *
from scipy.optimize import root
def trial(A,b,x):
 from flint import ctx
 ctx.prec=100
 p=Param(math.radians(A))
 bs=[b,b];x=[x[0],0]+x[1:]*2
 def f(x):
    return system(p,bs,x,False)[0]
 res=root(f,x)
 if not res.success:print('failed',b,res.message);return
 eq,ctr,dirs=system(p,bs,res.x,False)
 print(A,b.label(),res.x,ctr.span,ctr.r*180/math.pi,value(p,ctr,bs,dirs))
 print(dirs[0])
 pa=Param(arb(str(A))*arb.pi()/180)
 xs=[Jet(arb(x,1e-9),[int(i==j) for j in range(len(res.x))]) for i,x in enumerate(res.x)]
 eq,ctr,dirs=system(pa,bs,xs,True)
 print([e.x for e in eq])
 print(value(pa,ctr,bs,dirs).x)
if __name__=='__main__':
 for A,key in [(4.823,'M'),(4.7,'A')]:
    trial(A,Branch((1,1),-1,key,(),0),[.527])
 trial(3.5,Branch((1,1,1),-1,'MM',(0,),1),[.525,1.04])
