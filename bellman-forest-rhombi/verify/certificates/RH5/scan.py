from cases import *
def trial(A,c=.55,N=12):
 parameters(A)
 a,b,r,t=o.a,o.b,o.r,o.t
 l=r+c*a;h=t-c*a
 for k in range(4):
  d=[]
  for i in np.linspace(0,1,N+1):
   for j in np.linspace(0,1,N+1):
    p,q=l-a*i,h+a*j
    v=[p,p+a,q,q+a,b,[p+2*a,l+a,h,q-a][k]]
    d.append((round(float(opt(sorted(v))),2),round(float(i),2),round(float(j),2)))
  print(k,min(d))
if __name__=='__main__':
 for A in [5.9,5.4,5,4.9,4.85,4.84]:trial(A)
