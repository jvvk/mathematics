from poly import *
from tri import solve
def fix(a):
 t=brentq(lambda t:2*part(a,t)[1].real*cos(t-2*a)-1,.42,.65)
 J,T=part(a,t)
 x=cm.phase(J-2*T.real)-pi/2;y=cm.phase(T-J)-pi/2
 return t,x,y,path(a,t,t)
if __name__=='__main__':
 for aa in [6.69,6.68,6.6,6.5,6.4,6.3,6.2,6.1,6,5.9,5.8,5.7,5.6,5.5,5.25,5]:
  a=aa*D;t,x,y,f=fix(a)
  print(aa,*[round(z/D,4) for z in (t,t-2*a,x,y)],round(f,10))
  tt=[t/D+i*aa for i in [-2,-1,0,1]]
  print(1e6*(solve(aa,tt+[-z for z in tt])+2/cos((30-aa/2)*D)-f))
