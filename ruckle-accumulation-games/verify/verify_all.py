"""Re-verify every step of Ruckle's conjecture for 1<=r<=6 in the band r+2<=n<=4r-1 (r<=5)
and r+2<=n<=3r+1=19 (r=6; n>=20 is covered by Hartke-Stolee f(6)=20 plus J4).
Usage: python verify_all.py [rmin rmax]   (default 1 6).
For each (n,k) the steps (h_j,v_j) of g are computed exactly (gsteps). Each step is either
k|n (Baranyai, cited), an EKR step (H=2, N=C(n-1,k-1)+1, n>=2k), or must have a certificate
certs/cert_n_k_j.pkl with N=v_j+1 and H=h_{j+1}, which is then checked by check.check()."""
import os, sys, pickle, time
from fractions import Fraction
from math import comb
_here=os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
for _d in (_here, os.getcwd()):
    if os.path.exists(os.path.join(_d,'check.py')) and os.path.isdir(os.path.join(_d,'certs')):
        os.chdir(_d); break
exec(open('check.py').read().split("if __name__")[0])
bad=0; ncert=0; T=time.time()
rmin,rmax=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (1,6)
for r in range(rmin,rmax+1):
    for n in range(r+2,(4*r if r<=5 else 3*r+2)):
        k=n-r
        if n%k==0: print(f"({n},{k}) k|n: Baranyai"); continue
        if n%r==0 and len(gsteps(n,k))==2 and not os.path.exists(f'certs/cert_{n}_{k}_0.pkl'):
            print(f"({n},{k}) step 0: r|n, Leong-Dimakis-Ho Cor. 3"); continue
        if (n,k)==(3,2): print("(3,2) step 0: by hand (three 2-subsets of [3] form a triangle, tau*=3/2)"); continue
        st=gsteps(n,k)
        assert st[0][0]==1 and st[-1]==(Fraction(n,k),comb(n,k))
        for j in range(len(st)-1):
            N=st[j][1]+1; H=st[j+1][0]; f=f'certs/cert_{n}_{k}_{j}.pkl'
            if os.path.exists(f):
                c=pickle.load(open(f,'rb'))
                assert c['n']==n and c['k']==k and c['N']==N and Fraction(c['H'])==H, f
                t=time.time(); nodes=check(c); ncert+=1
                print(f"({n},{k}) step {j}: f<={N-1} for h<{H}  certificate OK, {nodes} nodes, {time.time()-t:.1f}s",flush=True)
            elif H==2 and N==comb(n-1,k-1)+1 and n>=2*k:
                print(f"({n},{k}) step {j}: EKR")
            else:
                print(f"({n},{k}) step {j}: MISSING"); bad+=1
print(f"certificates checked: {ncert}; missing: {bad}; total {time.time()-T:.0f}s")
print("ALL STEPS VERIFIED" if bad==0 else "INCOMPLETE")
