"""Independent floating-point check of B(14, 2/3) and the margins of Theorem 1.3."""
import numpy as np
from math import exp
g=0.5772156649015329; c=exp(-3*g)/6; h=1e-4; T=40.0; n=int(T/h)+1; t=np.arange(n)*h
F=np.zeros(n); N1=int(1/h); F[:N1+1]=c*t[:N1+1]**3; cum=np.zeros(n); cum[:N1+1]=c*t[:N1+1]**4/4
for i in range(N1+1,n):
    a=cum[i-1]+h*F[i-1]/2; F[i]=(4*a-3*cum[i-N1])/(t[i]-2*h); cum[i]=a+h*F[i]/2
Fi=lambda x: np.interp(x,t,F)
r=np.linspace(14,120,400001); L=3/14**3*np.trapezoid(r**2*(1/Fi((r-1)/2)-1),r)
w=np.linspace(1/14,2/3,400001); B=3*np.trapezoid((1-1.5*w)/(w*Fi(7*(1-w))),w)
th=0.999
print(f"L(14)={L:.6f} B(14,2/3)={B:.6f} (claim <=4.3095)  margin 1-L-B/4.49={1-L-B/4.49:.5f}")
print(f"total bound {3/(th*2/3)+4.49:.4f} (<9)  coord bound {1/(th*2/3)+4.49:.4f} (<6)")
assert B<4.3095 and 3/(th*2/3)+4.49<9 and 1/(th*2/3)+4.49<6, B
print('OK: float agrees with the certified bound')
