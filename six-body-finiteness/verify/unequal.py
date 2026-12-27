import sympy as s
p,x=s.symbols('p x')
q=1-p
T=p**-2
Q=q**-2
y=-q**2*(1+T*x)
def num(w):return s.cancel(w).as_numer_denom()[0]
w=s.factor(s.resultant(num(T*x**3+Q*y**3+1),num(p*y*y+q*x*x-x*x*y*y),x))
print(w)
for f,d in s.factor_list(w)[1]:
 print(f,d,s.intervals(f,eps=s.Rational(1,10**5),inf=0,sup=s.Rational(1,2)))
print(s.factor(num(T-Q-1)))
g=num(T-Q-1)
r=s.cancel(w/p**15/g)
assert r.is_polynomial(p) and s.count_roots(r,0,s.Rational(1,2))==0
assert s.gcd(g,s.diff(g,p))==1
