# Fourier transform of E_p = {xyz=0} in F_p^4; check |S(h;p)| = O(p) when p does not divide x(h)y(h)z(h)
import numpy as np, sys
def forms(a0,a1,a2,a3):
    x = a0*a0+a1*a1-a2*a2-a3*a3 + 2*(a1*a2-a0*a3) + 2*(a1*a3+a0*a2)
    y = a0*a0-a1*a1+a2*a2-a3*a3 + 2*(a1*a2+a0*a3) + 2*(a2*a3-a0*a1)
    z = a0*a0-a1*a1-a2*a2+a3*a3 + 2*(a1*a3-a0*a2) + 2*(a2*a3+a0*a1)
    return x,y,z
print("p  #E  #{x=y=0} predicted  max|S|/p (p∤F(h))  max|S|/p^2 (p|F(h),h≠0)  #h generic  max|S_x+p| generic")
for p in [7,11,13,17,19,23,29,31,37]:
    r = np.arange(p)
    a0,a1,a2,a3 = np.meshgrid(r,r,r,r,indexing='ij')
    x,y,z = [f % p for f in forms(a0,a1,a2,a3)]
    E = ((x==0)|(y==0)|(z==0)).astype(float)
    S = np.fft.fftn(E)            # S[h] = sum_r E(r) e(-h.r/p); modulus symmetric
    Sx = np.fft.fftn((x==0).astype(float))
    F = (x*y*z) % p               # same forms evaluated at h (dual form = x/3)
    gen = (F!=0)
    nz = np.ones_like(gen); nz[0,0,0,0]=False
    bad = (~gen)&nz
    xy = int(((x==0)&(y==0)).sum())
    # prediction: union of planes. n1 = #sqrt(3) (0 or 2), n2 = #sqrt(-3) (0 or 2)
    q3 = 2 if pow(3,(p-1)//2,p)==1 else 0
    qm3 = 2 if pow(p-3,(p-1)//2,p)==1 else 0
    k = q3+qm3
    if k==0: pred=1
    elif k==2: pred=2*p*p-1
    else: pred=4*p*p-4*p-2+4-1
    assert xy==pred, (p,xy,pred)
    xyz = int(((x==0)&(y==0)&(z==0)).sum())
    assert xyz==(2*p*p-1 if qm3 else 1), (p,xyz)   # {0} and the planes U_K, one per v-stable line K
    assert float(np.abs(S[gen]).max())<=3.31*p, p
    print(p, int(E.sum()), xy, pred, round(float(np.abs(S[gen]).max())/p,3),
          round(float(np.abs(S[bad]).max())/p**2,3), int(gen.sum()),
          round(float(np.abs(Sx[gen]+p).max()),6))
print('OK: counts of x=y=0 and x=y=z=0 as predicted and |S| <= 3.31p at generic h for 7 <= p <= 37')
