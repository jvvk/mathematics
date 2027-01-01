import numpy as np
H=np.linspace(.0,1,1001)
def far(h):
 return 4*h**3+2*((1+h*h)**1.5-1-h**3)
def near(h,d):
 l=np.minimum((1-d)/2,h*2**-.5)
 return 2*(h**3+3*h*h*l-2*l**3)
for d in np.arange(.1,1.01,.025):
 h=H*d
 r=(far(h)+near(d-h,d))/d
 print('%.3f %.5f %.5f %.5f'%(d,min(r),H[r.argmin()],r[500]))
