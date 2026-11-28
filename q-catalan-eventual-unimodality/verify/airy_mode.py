"""Mode x* of the Brownian excursion area (Airy) density, quoted in the remark after Theorem bulk.
Expected output: mass 1, mean sqrt(pi/8), x* = 0.56300738, sqrt(2) x* = 0.79621267."""
# Brownian excursion area density (Takacs/Janson eq. for f_A):
# f(x) = 2*sqrt(6)/x^2 * sum_k v_k^{2/3} e^{-v_k} U(-5/6,4/3,v_k), v_k = 2|a_k|^3/(27 x^2)
import mpmath as mp
mp.mp.dps=30
zs=[abs(mp.airyaizero(k)) for k in range(1,60)]
def f(x):
    s=0
    for a in zs:
        v=2*a**3/(27*x**2)
        s+=v**(mp.mpf(2)/3)*mp.e**(-v)*mp.hyperu(-mp.mpf(5)/6,mp.mpf(4)/3,v)
    return 2*mp.sqrt(6)/x**2*s
print("mass",mp.quad(f,[0.05,0.5,1,2,4]))
print("mean",mp.quad(lambda x:x*f(x),[0.05,0.5,1,2,4]), mp.sqrt(mp.pi/8))
xs=mp.findroot(lambda x: mp.diff(f,x),0.55)
print("mode x*",xs," sqrt2 x*",mp.sqrt(2)*xs)
