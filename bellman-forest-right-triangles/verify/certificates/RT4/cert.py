from bounds import *
import itertools,functools,json,sys
from scipy.optimize import linprog
from wprobe import best as approx
D=10**9
cut=174000000
# mode A both early; B right late at cut early at t; C right late at t; D both t late; E both late cut either early
def ranges(mode):
 for side in (0,1):
    for i in range(7):
        for j in range(i,7):
            if j!=6 and (i==0 or (mode=='C' and side and i<=2) or mode=='D' and i<=2):continue
            if j==6 and i>1 and (not side or mode!='C') and mode!='D':continue
            yield side,i,j
# D different use only 0 and pi+t, W,U late at t, t includes h always
def arr(K,J,f,g,row,d):
 # integer scaling d^3, K,J stand for k slots polarized, multiplied by 2
 h,p,w,z,u,v,T=row;W=w+z;U=u+v
 k=(K+J)*d;q=2*K*J;r=2*d*d;R=q+r
 def a(f,g,h,p,w,z,U,T):
    return [(w*R*f,w*R*d),(z*R*f,z*R*d),(h*k*d,h*r*d),(p*k*d,p*q*d),(U*(k*d+q*g),U*k*g-U*q*d),( (w+z)*(k*d-r*f),-(w+z)*(r*d+k*f)),(0*T,-T)]
 return a(f,g,h,p,w,z,U,T*k*d),a(g,f,p,h,u,v,W,(R*(h+p)-T*k)*d)
def weights(mode,K,F,G):
 k,f,g=K/D,F/D,G/D
 aa=np.array(arr(k,k,f,g,np.eye(7),1))
 vec=aa[:,:,0]+1j*aa[:,:,1]
 rows=np.array([np.sum(vec[s,i:j+1],axis=0) for s,i,j in ranges(mode)])
 goal=np.array([1,1,np.hypot(1,f),np.hypot(1,f),np.hypot(1,g),np.hypot(1,g),0])
 bounds=[(0,None)]*6+[(None,None)]
 if mode!='A':bounds[5]=(0,0)
 if mode=='E':bounds[3]=(0,0)
 if mode=='C':bounds[4]=(0,0)
 A=np.vstack((rows.real,-rows.real,rows.imag,-rows.imag))
 for _ in range(20):
    z=linprog(-goal,A,np.full(len(A),2*k),bounds=bounds,options={'primal_feasibility_tolerance':1e-9})
    t=rows@z.x
    idx=abs(t)>2*k+1e-8
    if not idx.any():break
    A=np.vstack([A,(rows[idx]*np.exp(-1j*np.angle(t[idx]))[:,None]).real])
 return [int(round(a*D)) for a in z.x]
def sq(x):return x*x
def line(lo,hi):
 # choose min formula upper bound on E; affine lower on reciprocal via mean value
 k=I(lo*10**6,hi*10**6);m=I((k.l+k.h)//2)
 f=I(int(approx(m.l/S)*S))
 assert Q(100)<f<Q(140)
 fun=(lambda x:1/par(x)[2]) if m.l<711450000000000 else (lambda x:1/val(x,f))
 y=fun(m);dy=fun(Jet(k,1)).d
 return [(y+(x-m)*dy).l for x in (I(k.l),I(k.h))]
def tangent(x,y):
 m=(x+y)//2
 return [(D*D+m*a)*S//(D*(1+isqrt(D*D+m*m))) for a in (x,y)]
prod=itertools.product
def bp(mode,K,F,G,wts):
 # K,F,G endpoint pairs
 T=line(*K);L=tangent(*F);H=tangent(*G)
 polys={}
 for (i,j,l),row in wts.items():
    h,p,w,z,u,v,t=row
    for x,y,b,c in prod(range(2),repeat=4):
        key=i+x+y,j+b,l+c
        coeff=polys.setdefault(key,[0]*29)
        # k*linear reciprocal
        M=(K[x]*T[y]+K[y]*T[x])*D*D*((h+p)*S+(w+z)*L[b]+(u+v)*H[c])//(S*S)
        coeff[28]+=M
        for side,ar in enumerate(arr(K[x],K[y],F[b],G[c],row,D)):
            for n,(X,Y) in enumerate(ar):
                coeff[side*14+n*2]+=X
                coeff[side*14+n*2+1]+=Y
 for row in polys.values():
    B=row[-1]
    assert B>0
    for side in (0,1):
        a=row[side*14:side*14+14]
        for i in range(7):
            X=Y=0
            for j in range(i,7):
                X+=a[j*2];Y+=a[j*2+1]
                if j!=6 and (i==0 or (mode=='C' and side and i<=2)):continue
                if j==6 and i>1 and (not side or mode!='C'):continue
                if X*X+Y*Y>=B*B:return False
 return True
def run(mode,make):
 file=mode+'.json'
 db=json.load(open(file)) if not make or 'reuse' in sys.argv else {}
 @functools.lru_cache(None)
 def get(k,f,g):
    key=f'{k},{f},{g}'
    if make and key not in db:db[key]=weights(mode,k,f,g)
    r=db[key]
    assert len(r)==7 and all(type(i)==int for i in r) and min(r[:6])>=0
    if mode!='A':assert r[5]==0
    if mode=='C':assert r[4]==0
    if mode=="C" and f==cut:assert r[3]==0
    if mode=='E':assert r[3]==0
    return r
 def rec(K,F,G,depth=0):
    if F[0]>G[1]:return 0
    if K[0]>=960000000 and F[1]<=12000000:return 0
    if mode=="A" and inner(K,F,G):return 0
    data={(i,j,l):get(K[i],F[j],G[l]) for i,j,l in prod(range(2),repeat=3)}
    if bp(mode,K,F,G,data):return 1
    lengths=[K[1]-K[0],F[1]-F[0],G[1]-G[0]]
    assert max(lengths)>5000,(mode,K,F,G)
    a,b,c=lengths
    index=np.argmax([a,b*1.6,c*1.6])
    sets=[K,F,G];l,h=sets[index];m=(l+h)//2
    count=0
    for box in [(l,m),(m,h)]:
        sets[index]=box
        count+=rec(*sets,depth+1)
    return count
 n=0
 for lo,hi,f0 in ([(661,714,12000),(714,960,0),(960,970,12000)] if mode=='C' else [(661,710,0),(710,770,0),(770,880,0),(880,970,0)]):
    F=(cut,cut) if mode=='E' else (f0*1000,cut)
    G=(0,cut) if mode=='A' else (cut,cut)
    n+=rec((lo*10**6,hi*10**6),F,G)
    print(mode,hi,n,len(db),flush=True)
    if make:json.dump(db,open(file,'w'))
def inner(K,F,G):
 m=(F[0]+G[0])//2;M=(F[1]+G[1]+1)//2
 return K[0]>=710000000 and m>=100000000 and M<= (128000000 if K[1]<=770000000 else 124000000 if K[1]<=880000000 else 118000000 if K[1]<=950000000 else 117000000) and G[1]-F[0]<=32000000
if __name__=='__main__':
 for mode in sys.argv[1]:run(mode,'make' in sys.argv)
