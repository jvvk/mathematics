from over import *
from functools import lru_cache
from scipy.optimize import linprog
from profile import trial
import sys,json
SPAN=25
grid=range(-SPAN,SPAN+1)
# columns 0=p,1=J,2..52=nu
def model(k,iv=False):
 def num(n,d=1):return Jet(conv(n)/d) if isinstance(k,Jet) else conv(n)/d if iv else n/d
 c=1/rt(1+k*k);s=k*c;q=s*c;a=rt((1-s)/2);b=rt((1+s)/2)
 w=[num(i,200) for i in grid]
 p=[1,0]+[0]*len(w);J=[0,1]+[0]*len(w);U=[0,0]+[1]*len(w)
 W=[1,1]+[rt(1+v*v) for v in w]
 rx=[0,c]+[c*(a+b*v) for v in w]
 ry=[1,s]+[c*(b-a*v) for v in w]
 R=([q,2*c]+rx[2:],[c*c,0]+ry[2:])
 F=([q,2*c]+[2*(b+a*v) for v in w],[c*c,0]+[0]*len(w))
 base=num(107748,100000)+num(113,1000)*(k-num(36315,100000))
 directions=[(r,i) for r in range(3) for i in (range(110,182,2) if r==0 else range(580,901,4))]
 def row(i):
    if i==-1:return [-z for z in W],num(14,10**6)-base
    if i<len(directions):
        j,l=directions[i];X,Y=[(rx,ry),R,F][j];v=num(l,1000)
        return [v*x+y for x,y in zip(X,Y)],rt(1+v*v)
    j=i-len(directions);v=w[j]
    pos=[0,0]+[num(max(0,r-grid[j]),200)+s*num(max(0,-r-grid[j]),200) for r in grid]
    return [x*(a-b*v)+y*(b+a*v)+z for x,y,z in zip(*R,pos)],rt(1+v*v)
 minus=lambda X:[-v for v in X]
 goals=[(W,base+num(12,10**6)),(minus(p),-num(85,100)),(minus(J),-num(8,100)),(U,num(11,100)),(rx,num(148,1000)),(minus(rx),-num(132,1000)),(F[0],num(65,100)),(minus(R[0]),-num(50,100))]
 return locals()
def suggest(k):
 d=model(k)
 rows=[d['row'](i) for i in range(len(d['directions'])+len(grid))]+[d['row'](-1)]
 A,b=map(np.array,zip(*rows))
 cert=[]
 for g,(obj,mx) in enumerate(d['goals']):
    sol=linprog(-np.array(obj),A if g else A[:-1],b if g else b[:-1],options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    assert -sol.fun<mx,(k,g,-sol.fun,mx)
    cert.append({str(i if i<len(rows)-1 else -1):round(-x*S) for i,x in enumerate(sol.ineqlin.marginals) if x<0})
 low=[]
 for u in [0,-2,2]:
    val,x=trial(k,u/1000)
    low.append([max(0,round(float(v)*S*(1-0.000003))) for v in x])
 return cert,low
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def atom(k,sol,pert):
 m=model(k,True);W=m['W']
 # lower trial nodes j/200, |j|<=12
 assert len(sol)==27
 a=sol[:2]+[0]*13+sol[2:]+[0]*13
 assert len(a)==len(W)
 s=m['s'];b=m['b'];A=m['a']
 x,y=dot(m['rx'],a),dot(m['ry'],a)
 out=[-x*x-y*y+(1+conv(pert)/1000)*(1+conv(pert)/1000)]
 x,y=[dot(r,a) for r in m['R']]
 out+=[1-x*x-y*y]
 for j in range(12,-13,-1):
    v=conv(j)/200
    mass=a[27+j]+s*a[27-j]
    x=x+mass*(b+A*v);y=y-mass*(A-b*v)
    out+=[1-x*x-y*y]
 target={0:-14,-2:-480,2:310}[pert]
 out+=[dot(W,a)-m['base']-conv(target)/10**6]
 return out
def bounds(k,cert,keys):
 d=model(k,True)
 row=lru_cache(None)(d['row'])
 out=[]
 for j,(goal,bd) in enumerate(d['goals']):
    y=cert[j]
    assert j or -1 not in keys[j]
    coeff=[-z for z in goal]
    for i in keys[j]:
        col,cost=row(i)
        coeff=[a+y[i]*b for a,b in zip(coeff,col)]
        bd=bd-y[i]*cost
    out.append([bd]+coeff)
 return out
def cv(x):return x.x if isinstance(x,Jet) else conv(x)
def interp(a,b,j):
 if j==0:return I(a)
 if j==1:return I(b)
 return Jet(I(min(a,b),max(a,b)),I(b-a))
def minseg(a,b,d):
 der=conv(d.d if isinstance(d,Jet) else 0)
 return min(cv(a).l,cv(b).l)-(der.h-der.l+3)//4
def check(l,r,L,R):
 assert len(L[0])==len(R[0])==8 and len(L[1])==len(R[1])==3
 keys=[sorted({int(h) for h in x}|{int(h) for h in y}) for x,y in zip(L[0],R[0])]
 A=[];B=[]
 for j in range(3):
    def it(a,b):
        assert type(a)==type(b)==int and min(a,b)>=0
        return interp(a,b,j)
    k=it(l,r)
    W=[{i:it(x.get(str(i),0),y.get(str(i),0)) for i in z} for z,x,y in zip(keys,L[0],R[0])]
    A.append(bounds(k,W,keys))
    B.append([atom(k,[it(u,v) for u,v in zip(x,y)],p) for x,y,p in zip(L[1],R[1],[0,-2,2])])
 for j,t in enumerate(zip(*A)):
    z=[minseg(*s) for s in zip(*t)]
    # sum of variables <2 by x/y terminal row alone
    assert z[0]+2*min(0,min(z[1:]))>0,('upper',j,l,r,z[0]/S,min(z[1:])/S)
 for j,t in enumerate(zip(*B)):
    z=[minseg(*s) for s in zip(*t)]
    assert min(z)>0,('lower',j,l,r,min(z)/S,z[-1]/S)
def run(make):
 db={} if make else json.load(open('central.json'))
 def get(x):
    if make and str(x) not in db:db[str(x)]=suggest(x/S)
    return db[str(x)]
 def rec(l,r):
    a,b=get(l),get(r)
    try:check(l,r,a,b);return 1
    except AssertionError as e:
        if r-l<=10**10:raise
        m=(l+r)//2
        return rec(l,m)+rec(m,r)
 count=0
 for i in range(10):
    x=(363150+i*836)*10**9
    count+=rec(x,x+836*10**9)
    print('central',i,count,flush=True)
    if make:json.dump(db,open('central.json','w'))
if __name__=='__main__':run('make' in sys.argv)

