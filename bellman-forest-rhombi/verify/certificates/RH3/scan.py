from tri import *
def val(a,t,w):
 def side(v):
  return [v-a,v,v+a]+list(np.linspace(v-a,25.5,15)[1:])
 return solve(a,side(t)+[-x for x in side(w)])+2/cos((30-a/2)*D)
if __name__=='__main__':
 from poly import opt
 from round2.experiments.extra import fixed
 for a in [8.04,8.026,8.01,7.95,7.7,7.4,7.2,7,6.8]:
  t,x,y,f=opt(a*D)
  if a>8.026:t,d,w,e,h,f=fixed(a);t*=D
  t/=D
  print(a,t)
  for z in [0,.02,.05,.1,.2,.4,.6,1,1.5,2]:
   print(z,round((val(a,t+z,t-z)-f)*1e6,4),end='; ')
  print()
