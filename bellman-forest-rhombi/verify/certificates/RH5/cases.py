from model import *
import model as o
def rows(A,i,j,c=.5):
 a,b,r,t=o.a,o.b,o.r,o.t
 l=r+c*a;h=t-c*a
 p=l-a*i
 q=h+a*j
 for k in ([0,1] if i else [1]):
  for w in ([0,1] if j else [1]):
   yield str(k)+str(w),sorted(set([p,p+a,q,q+a,b,l+a if k else p+2*a,h if w else q-a]))
def scan(A,c=.5,N=10):
 parameters(A)
 d={}
 for i in np.linspace(0,1,N+1):
  for j in np.linspace(0,1,N+1):
   for key,v in rows(A,i,j,c):
    f=opt(v)
    d[key]=min(d.get(key,(1e9,)),(round(f,1),round(float(i),2),round(float(j),2),np.round(np.array(v)/D,2).tolist()))
 print(d)
if __name__=='__main__':
 for a in [5.9,5.7,5.5,5.3,5.1,5,4.9,4.8,4.7]:scan(a)
