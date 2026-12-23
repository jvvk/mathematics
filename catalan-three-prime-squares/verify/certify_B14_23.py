# Integer/rational certificate: B(14,2/3) = 3 * int_{1/14}^{2/3} (1-3w/2)/(w F(7(1-w))) dw <= 4.3095
# Inputs (paper, Section 5 and Appendix A): F = c t^3 on [0,1] with c > 0.029498 (proved in certify_L_B0.py);
#   F nondecreasing, F <= 1;
#   t F(t) = int_0^t F + 3 int_{t-1}^t F  (11). Left sums of a nondecreasing function are lower bounds.
from fractions import Fraction as Fr
N=4200; H0=10**20
clo=Fr(29498,10**6)
f=[0]*(7*N+1)
for i in range(N+1):
    f[i]=(clo.numerator*H0*i**3)//(clo.denominator*N**3)
pre=[0]*(7*N+2)
for i in range(N+1): pre[i+1]=pre[i]+f[i]
for i in range(N+1,7*N+1):
    v=(pre[i]+3*(pre[i]-pre[i-N]))//i
    f[i]=min(H0,max(f[i-1],v))
    pre[i+1]=pre[i]+f[i]
assert N%14==0 and N%3==0
tot=Fr(0)
for j in range(N//14, 2*N//3):
    left=Fr(2*N-3*j, 2*j)               # (1-3w/2)/w at left endpoint w=j/N (decreasing, nonnegative on the range)
    assert left>=0
    idx=7*N-7*(j+1)                     # grid index of 7(1-w) at right endpoint (1/F(7(1-w)) increasing in w)
    assert f[idx]>0
    tot+=left*Fr(H0,f[idx])*Fr(1,N)
B=3*tot
print("B(14,2/3) <= %.6f"%float(B))
assert B<=Fr(43095,10000)   # paper: B(14,2/3) <= 4.3095
w0=Fr(449,100); theta=Fr(999,1000); slack=Fr(1001,1000)   # slack absorbs the factor sqrt(3) for large M
assert Fr(99,100)-B/w0>0
assert 3/(2*theta)*slack+w0<6 and 9/(2*theta)+w0<9
print("0.99 - B/w0 >= %.5f ; coord: %.4f < 6 ; total: %.4f < 9"%(float(Fr(99,100)-B/w0),float(3/(2*theta)*slack+w0),float(9/(2*theta)+w0)))
print('OK: B(14,2/3) <= 4.3095, margin and exponent bounds hold')
