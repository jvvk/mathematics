from scipy.optimize import minimize_scalar as mn, brentq
def end(s,g,v=.5):
 def E(d):
  u=1-d
  return s*d*d/2+d**3/6+u**3/6+v**3/6+g*(u*u+v*v)/4-g**3/12+(1-v)**3/3
 o=mn(E,bounds=(0,.5),method='bounded')
 return o.fun,o.x
def calc(s,p):
 def fun(g):
  return mn(lambda v:end(s,g,v)[0],bounds=(.39,.61),method='bounded').fun
 opt=mn(lambda g:-fun(g),bounds=(1,1.2),method='bounded')
 m=mn(lambda g:-end(s,g)[0],bounds=(1,1.2),method='bounded')
 print('s %5.2f gideal %.4f gdrop %.4f loss %.5f'%(s,m.x,opt.x,opt.fun-m.fun),end=' ')
 for v in [.396,.44,.46,.48,.5]:
  g=max(1,brentq(lambda g:g*g-(1-end(s,g,v)[1])**2-v*v-4*p,.7,2))
  print('%.4f %+.6f'%(g,-opt.fun-end(s,g)[0]),end=' | ')
 print()
if __name__=='__main__':
 for p in [.09,.095,.1,.11]:
  print('p',p)
  for s in [2.64,3,3.5,4,4.5,5,6,8,10,20,1000]:
   calc(s,p)
