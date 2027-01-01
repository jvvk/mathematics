from local import *
from certify import bands
def inputs():
 for i in range(482300,590000):
  a=D*R(2*i+1,1)/200000
  r=root(a)
  f,k,l=curvature(a,r)
  assert abs(k)+abs(l)+abs(f)/R('2.26')<R('.75'),(a/D,f,k,l)
  assert formula(a,r)<R('1.13')
  t=data(a,r)[0]
  assert abs(r/D-(R('18.307')+R('.205')*(R('5.9')-a/D)))<R('.003')
  assert abs(t/D-(R('30.258')+R('.648')*(R('5.9')-a/D)))<R('.003')
 print('107700 curvature and predictor checks',flush=True)
def locals_():
 n=16
 for lo,hi,rad in bands:
  if lo<R('482.35'):
   check(D*R(9647,1)/2000,R(rad),n)
   print('482.3 482.4 local checks',n*n,flush=True)
   continue
  start=2412 if lo<484 else lo*5
  for i in range(start,hi*5):
   a=D*R(2*i+1,1)/1000
   check(a,R(rad),n)
  print(lo,hi,'local checks',(hi*5-start)*n*n,flush=True)
if __name__=='__main__':
 for A in ['4.823','4.824','4.84','4.85','4.9','5','5.25','5.5','5.75','5.9']:
  a=R(A)*D
  r=root(a)
  print(A,*[v.str(16) for v in [r/D,data(a,r)[0]/D,2*formula(a,r),2*a.sin()*formula(a,r)]],flush=True)
 locals_()
 inputs()
