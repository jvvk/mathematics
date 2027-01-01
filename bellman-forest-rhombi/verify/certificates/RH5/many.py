from model import *
def chain(a,r,n,ds,show=False):
 b=pi/2-a/2
 X=.5/cos(r)
 q=(X-cos(b))/sin(b)
 y=b-2*atan(q)
 T=u(b)*(1-1j*q)
 g=(y-r-n*a)/(n-1)
 w=[r]+[r+i*(a+g)+ds[i-1] for i in range(1,n-1)]+[y-a]
 z=[u((p+a+t)/2)/cos((t-p-a)/2) for p,t in zip(w,w[1:])]
 path=[2*X]+z+[T]
 if show:
  h=[cmath.phase(t-p)-pi/2 for p,t in zip(path,path[1:])]
  return np.array([t-p-2*a for p,t in zip(w,w[1:])])/D,np.array([h[i+1]-h[i]-2*(w[i+1]-w[i]-a) for i in range(n-1)])/D
 return 2*sum(abs(t-p) for p,t in zip(path,path[1:]))
def trial(A,n):
 a=A*D
 m=minimize(lambda x:chain(a,x[0],n,x[1:]),[17.5*D]+[0.]*(n-2),tol=1e-10)
 print(A,n,round(m.fun,10),np.round(m.x/D,3),*[np.round(z,3) for z in chain(a,m.x[0],n,m.x[1:],True)])
if __name__=='__main__':
 for A in [4.3,4,3.8,3.7,3.6,3.5,3.4,3.2,3.1,3,2.9,2.7]:trial(A,3)
 for A in [2.6,2.5,2.4,2.3,2.2,2.1,2]:trial(A,4)
 for A in [1,.5]:trial(A,round(9/A))
