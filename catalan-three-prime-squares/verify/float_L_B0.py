"""Independent floating-point check of the sieve constants L and B0, paper (5.4) and (5.5).
F solves t F(t) = int_0^t F + 3 int_{t-1}^t F, with F(t) = c t^3 on [0,1], c = e^{-3 gamma}/6.
Solved by trapezoid stepping on a fine grid (a different scheme from certify_L_B0.py's integer lower sums)."""
import numpy as np
from math import exp
g = 0.5772156649015329
c = exp(-3*g)/6
h = 1e-4; T = 40.0; n = int(T/h)+1
t = np.arange(n)*h
F = np.zeros(n); N1 = int(1/h)
F[:N1+1] = c*t[:N1+1]**3
cum = np.zeros(n); cum[:N1+1] = c*t[:N1+1]**4/4
for i in range(N1+1, n):
    # tF = cum(t) + 3(cum(t)-cum(t-1)); cum(t) = cum(t-h) + h(F(t-h)+F(t))/2  -> solve for F(t)
    a = cum[i-1] + h*F[i-1]/2
    j = i - N1
    # 4*cum(t) - 3*cum(t-1) = t F ; cum(t) = a + h F/2
    F[i] = (4*a - 3*cum[j]) / (t[i] - 2*h)
    cum[i] = a + h*F[i]/2
Fi = lambda x: np.interp(x, t, F)
print("F(1)=%.6f F(7)=%.6f F(1.75)=%.6f F(inf~40)=%.8f" % (Fi(1), Fi(7), Fi(1.75), F[-1]))
r = np.linspace(14, 120, 400001); y = r**2*(1/Fi((r-1)/2) - 1)
L = 3/14**3*np.trapezoid(y, r)
w = np.linspace(1/14, 3/4, 400001); z = (1-4*w/3)/(w*Fi(7*(1-w)))
B0 = 3*np.trapezoid(z, w)
print("L=%.6f (claim <0.01)  B0=%.6f (claim <4.82)  margin 0.99-B0/4.9=%.5f" % (L, B0, 1-L-B0/4.9))
assert L<0.00449 and B0<4.7912, (L,B0)
print('OK: floats agree with the certified bounds')
