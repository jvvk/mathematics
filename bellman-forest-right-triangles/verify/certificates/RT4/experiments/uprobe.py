from upper import *
k=.511334518
for f0 in [0,.03,.06,.09,.098]:
 v=find(lambda v:fun(k,[*v,f0],1)[:6],guessU(k,0)).x
 z=fun(k,[*v,f0],1,True)
 c,s,q,G,g,x,H,X,h,T,U,D,tau,L,l,delta,A,a,B,b,n,m,d,y=[z[i] for i in 'c s q G g x H X h T U D tau L l delta A a B b n m d y'.split()]
 pts=[(0,0),(x,H),(X,h),(T,U),add((T,U),scale(f0,e(tau))),(x+D,0)]
 def check(uv):
    u,v=uv
    o=np.array(pts)@np.array([(u+k*v,k*u-v),(-u+v/k,u/k+v),(-v/q,-u/q)]).T
    return round(float(sum(o.max(axis=0))),6)
 print(f0,np.round([n,m,d,y],4))
 for name,r in [('gamma',(G,-g)),('delta',neg(delta)),('top',(L,l)),('tau',tau),('A',(A,a)),('B',(B,b))]:
    print(name,[check(u) for u in [scale(-1,r),mul((c,s),r),mul((s,-c),r)]])
