"""Check the algebra in proof.md with SymPy."""
from sympy import symbols, cancel, factor
r=symbols('r',positive=True)
x=r**2;k=1/r;R=k+r;T=2*r/3
M2=1+x/9
a=(x-1)*(3-x)/(3*x)
b=(x+3)*(x-1)/(3*(x+1))
den=9*(x+1)
cases=[
 (T/R,[
   [4*x/den,(x+3)**2/den,None,0,None,0],
   [(x**3+9*x*x+3*x-9)/(x*den),(-3*x*x+10*x+9)/den,(5*x-3)/(3*x),a,b/x,0]]),
 ((k-r/3)/R,[
   [None,(x+3)*(x*x+6*x-3)/(x*den),(3-x)/3,None,a,a],
   [(x-3)**2/den,16*x/den,(3-x)/3,0,0,0]])]
for q,tables in cases:
 p=1-q
 for side,entries in zip([[(p,p*r),(q,-q*k),(0,-T)],[(p,p*k),(q,-q*r),(0,T-R*p)]],tables):
    for row,v in zip([(0,),(1,),(2,),(0,1),(1,2),(0,1,2)],entries):
        if v is None:continue
        actual=M2-sum(sum(side[i][j] for i in row)**2 for j in range(2))
        assert cancel(actual-v)==0
print('PASS both straight cases')
C=symbols('C',positive=True)
l=r/3;h=l*C/(1+C)
F=(1+k*l-1/C)/R*(1/l+r)-1+2*(k-h)/R
J=11+3*l*l-9/C**3
assert cancel(factor(F-J/(1+r*r)).subs(r**2,9*(1/C**2-1)))==0
print('PASS transition')
