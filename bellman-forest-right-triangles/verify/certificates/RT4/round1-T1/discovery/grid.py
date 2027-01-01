import numpy as np
from scipy.optimize import linprog
R=np.sqrt(3)
z=np.array([0,.378937,.896575+.896575j,1.275512+.896575j])*np.exp(-1j*np.pi/4)
def pol(a):return np.exp(1j*np.deg2rad(a))
# theta is -y normal, others at -90 & +150
def supports(z,ang):
    n=pol(ang)
    h=np.real(n[:,None]*np.conj(z))
    return h.max(axis=1),h.argmax(axis=1)
def data(z,ang):
    H=[]; I=[]
    for d in [-90,0,150]:
        h,i=supports(z,ang+d)
        H.append(h);I.append(i)
    return np.array([1,R,2])@H,np.array(I).T
if __name__=='__main__':
 print(z)
 a=np.arange(-180,180,5)
 for x,y,i in zip(a,*data(z,a)):
    print(x,round(y,4),i)
