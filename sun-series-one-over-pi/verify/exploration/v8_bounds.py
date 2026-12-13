"""V8: root-selection bounds: |q(tau0)| < rho_max, B_M(rho_max) < stated, and the resulting R range."""
from mpmath import mp, mpf, exp, pi, sqrt
mp.dps=30
divs={30:{1:-1,2:-1,3:1,5:1,6:1,10:1,15:-1,30:-1},10:{1:2,2:2,5:-2,10:-2}}
def B(M,r): return sum(abs(e)*d*r**d/(1-r**d)**3 for d,e in divs[M].items())
rows=[(1,30,exp(-2*pi/sqrt(6)),mpf(2)/25,0.13,'R>12',lambda r,b:(1/r)*exp(-b)+2-r*exp(b)),
      (2,10,exp(-2*pi/sqrt(2)),mpf(1)/80,0.03,'R>80',lambda r,b:(1/r)*exp(-b)+6-25*r*exp(b)),
      (3,30,exp(-2*pi*sqrt(mpf(7)/60)),mpf(3)/25,0.23,'R<-4',lambda r,b:-((1/r)*exp(-b)-2-r*exp(b))),
      (4,30,exp(-2*pi/sqrt(15)),mpf(1)/5,0.52,'R>4',lambda r,b:(1/r)*exp(-b)+2-r*exp(b))]
for c,M,q,rho,bst,rng,Rb in rows:
    b=B(M,rho)
    print(c,'|q|=',mp.nstr(q,6),'<',rho,q<rho,' B=',mp.nstr(b,6),'<',bst,b<bst,' R-bound (|E|>=e^-B/rho, |1/E|<=rho e^B):',mp.nstr(Rb(rho,b),6),rng)
