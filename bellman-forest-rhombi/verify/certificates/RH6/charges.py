from flint import arb,ctx
ctx.prec=90
def r(t):return arb(str(t))
def near(x,h):
 # upper bound normal to a close neighbor
 l=((1-x)/2).min(r('0.5005').sqrt()*h)
 return 2*(h**3+r('3.003')*l*h*h-2*l**3)
def keep(x):
 h=(x/2).min(r('.396'))
 return 4*h**3+near(x,x-h)
def other(x):
 h=r('.35')*x
 return 4*h**3+near(x,x-h)+r('3.018')*(h*h+h**4/4)-2*h**3
def required(x):
 # min .9999*(j+t^3) - .56*(j+t) at total length >=x for j=1 or more
 t=(x-1).max((r('.56')/r('2.9997')).sqrt())
 return (r('.9999')*(1+t**3)-r('.56')*(1+t)).min(r('.70'))
def grid(n):
 return [arb(2*i+1,1)/(2*n) for i in range(n)]
def test():
 for d in grid(5000):
  assert 2*d*d+r("3.003")*d*(1-d)<r("2.003")
 # normalized first charge, h scaled relative to the gap
 for d in grid(5000):
  assert r('.999')*(2*d**3+6*r('2.64')*d**2+4*(1-d)**3)>r('2.68')
 for d in grid(5000):
  if d>r('.1'):
   assert 2*near(d,d/2)<r('.56')*d,d
  assert other(d)-r('.56')*d<r('.47')
 print('one-dimensional bounds OK')
 # d is protected and e is unprotected
 def check(d,e,w):
  if d<e:return 0
  if keep(d)+other(e)-r('.56')*(d+e)<required(d+e):return 1
  assert w>r('.000001'),(d,e)
  w=w/2
  return sum(check(arb(d.mid()+i*w,w),arb(e.mid()+j*w,w),w) for i in (-1,1) for j in (-1,1))
 print('two-dimensional leaves',check(arb('0.5','0.5'),arb('0.5','0.5'),arb('.5')))
if __name__=='__main__':test()
