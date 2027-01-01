from upper import *
def checkU(k,i,skip=False):
 v=encU(k,i);z=fun(k,v,i,True)
 l,A,n,d,y,m=v[:6]
 c,s,r,R,L,a,B,b,p,G,g,C,S2,D,H,x,X,h,T,U,Y,J,f,tau,q=[z[key] for key in 'c s r R L a B b p G g C S2 D H x X h T U Y J f tau q'.split()]
 assert 0<l<s and 0<B<A<G<C and C>s and G<s and 0<S2<g and a>0 and b>0
 assert (c*A-s*a)*g+(c*a+s*A)*G<0
 assert 0<H and 0<D and 0<n and 0<m and 0<y and 0<U and d>0
 assert p>A and Y>0
 if i==0:
    assert skip or p<2*c*(s*a-c*A)
    assert D/s+H/c>1
 else:
    assert f>0 and (skip==True or J>0) and (skip==20 or J<2*(c*C-s*S2)) and tau[0]>s and tau[1]>s
 assert (p+A)*(p+A)+(k*p+b-a)*(k*p+b-a)<1
 assert (G+A)*(G+A)+(Y+s*J)*(Y+s*J)<1
 assert b>k*(A-B)
 gap1=gap(A,a,B,b)
 length=p+c*G+s*gap1+q*J
 assert length<conv(869)/1000 and c+gap1/2<1
 pts=[(0,0),(x,H),(X,h),(T,U),(x+D,0)]
 if i==2:pts.append(add((T,U),scale(f,e(tau))))
 def scores(u,v):
    return [[(i1*u1+j1*v1).l for i1,j1 in pts] for u1,v1 in [(u+k*v,k*u-v),(-u+r*v,r*u+v),(-R*v,-R*u)]]
 def tri(u,v):return [(-u,-v),(c*u-s*v,s*u+c*v),(s*u+c*v,s*v-c*u)]
 for t0,(u,v) in enumerate([(G,-g),(C,-S2),(L,l)]+([tau] if i==2 else [])):
    for j,(u1,v1) in enumerate(tri(u,v)):
        assert sum(max(row) for row in scores(u1,v1))>S,('edge',t0,j,k)
 for idx in [0,2]:
    pairs=[scores(*tri(u,v)[idx]) for u,v in [(A,a),(B,b)]]
    assert any(all(sum(r[b] for r,b in zip(mat,o))>S for mat in pairs) for o in product(range(len(pts)),repeat=3))
 return length
def critical(k,v,i):
 if i==2:return v[7]
 z=fun(k,v,0,True)
 return z['p']-2*z['c']*(z['s']*z['a']-z['c']*z['A'])
def switch(k):
 both=[]
 for i in [0,2]:
    checkU(k,i,True)
    v,box,dv=encU(k,i,True)
    both.append(v)
    assert critical(Jet(k,1),[Jet(x,y) for x,y in zip(v,dv)],i).d<0
    for x,sign in [(k.l,1),(k.h,-1)]:
        u=I(x);a=encU(u,i)
        assert all(b.l<z.l and z.h<b.h for z,b in zip(a,box))
        assert critical(u,a,i)*sign>0
 v=[I(min(x.l,y.l),max(x.h,y.h)) for x,y in zip(*both)]
 a,b=[fun(Jet(k),[Jet(x,int(i==j)) for i,x in enumerate(v)],0)[:2] for j in [0,1]]
 det=a[0].d*b[1].d-a[1].d*b[0].d
 assert det.l*det.h>0
 print('upper switch',k.l,k.h,det,flush=True)
if __name__=='__main__':
 k=I(5113345180*10**5,5113345182*10**5)
 switch(k)
 w=weights(.51132)
 print('other',w,cover(lambda u:other(u,conv(869)/1000,w),51129*10**10,51134*10**10),flush=True)
 for i,l,h in [(0,k.h,51134*10**10),(2,51129153*10**7,k.l)]:
    print('upper',i,l,h,cover(lambda x:checkU(x,i),l,h,1000),flush=True)

