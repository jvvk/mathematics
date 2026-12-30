"""Exact rational certificate: f12(1/2+z) - eps = s0(z) + z*s1(z), s0,s1 sums of squares (LDL^T, rational)."""
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, cvxpy as cp, sympy as s
from fractions import Fraction as Fr
c=[8192, 51200, 163840, 492032, 1304704, 2279328, 2302464, 1136744, 33780, -212652, -60264, 10935, Fr(19683,4)]
f=[Fr(v) for v in c[::-1]]  # f[i] coeff of z^i
eps=Fr(1000); f[0]-=eps
scale=np.array([1.0]*13)
Q0=cp.Variable((7,7),PSD=True); Q1=cp.Variable((6,6),PSD=True); tt=cp.Variable()
cons=[]
for d in range(13):
    e0=sum(Q0[i,d-i] for i in range(7) if 0<=d-i<7)
    e1=sum(Q1[i,d-1-i] for i in range(6) if 0<=d-1-i<6) if d>=1 else 0
    cons.append(e0+e1==float(f[d]))
cons+=[Q0>>tt*np.eye(7),Q1>>tt*np.eye(6)]
prob=cp.Problem(cp.Maximize(tt),cons); prob.solve(solver=cp.SCS,eps=1e-10,max_iters=200000)
print('status',prob.status,'min eig',tt.value)
def rat(M,den=10**6): return [[Fr(round(M[i][j]*den),den) for j in range(len(M))] for i in range(len(M))]
A=rat(Q0.value); Bm=rat(Q1.value)
for M in (A,Bm):
    for i in range(len(M)):
        for j in range(i): M[i][j]=M[j][i]
# fix exact equality: adjust Q0 diagonal-ish entries d: use Q0[k][d-k] with k = d//2 (if 2k=d diagonal) else Q0 entry pair
for d in range(13):
    cur=sum(A[i][d-i] for i in range(7) if 0<=d-i<7)+(sum(Bm[i][d-1-i] for i in range(6) if 0<=d-1-i<6) if d>=1 else 0)
    diff=f[d]-cur
    if d%2==0 and d//2<7: A[d//2][d//2]+=diff
    else:
        i=d//2; j=d-i
        if j<7: A[i][j]+=diff/2; A[j][i]+=diff/2
        else: Bm[(d-1)//2][(d-1)//2]+=diff
def ldl(M):
    n=len(M); L=[[Fr(0)]*n for _ in range(n)]; D=[Fr(0)]*n; M=[row[:] for row in M]
    for j in range(n):
        D[j]=M[j][j]-sum(L[j][k]**2*D[k] for k in range(j))
        if D[j]<=0: return None
        L[j][j]=Fr(1)
        for i in range(j+1,n): L[i][j]=(M[i][j]-sum(L[i][k]*L[j][k]*D[k] for k in range(j)))/D[j]
    return L,D
r0=ldl(A); r1=ldl(Bm); print('PSD exact:',r0 is not None, r1 is not None)
if r0 is None or r1 is None: raise SystemExit('not PSD')
z=s.symbols('z')
def sq(LD,deg):
    L,D=LD; n=len(D); terms=[]
    for j in range(n):
        lin=sum(s.Rational(L[i][j].numerator,L[i][j].denominator)*z**i for i in range(j,n))
        terms.append((s.Rational(D[j].numerator,D[j].denominator),lin))
    return terms
T0=sq(r0,6); T1=sq(r1,5)
expr=sum(d*lin**2 for d,lin in T0)+z*sum(d*lin**2 for d,lin in T1)
target=sum(s.Rational(v.numerator,v.denominator)*z**i for i,v in enumerate(f))
print('exact identity:',s.expand(expr-target)==0)
if s.expand(expr-target)!=0: raise SystemExit('SOS identity fails')
import pickle; pickle.dump(dict(T0=T0,T1=T1,eps=1000),open(os.path.join(HERE,'sos.pkl'),'wb'))
print('max denominator digits',max(len(str(s.fraction(co)[1])) for d,lin in T0+T1 for co in [d]+s.Poly(lin,z).coeffs()))
