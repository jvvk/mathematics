import sympy as S
from itertools import permutations
s,v=S.symbols('s v')
t=s+1
def polycheck(w,d,target):
 M=sum(w)
 for ids in permutations(range(3)):
    i,j,k=ids;a,b,c=w[i],w[j],w[k]
    u=1+v;h=1+2*v
    N=a*b*u**2+a*c*h*h+b*c*v*v
    A=d[i]*(d[j]*h*h+d[k]*u*u)
    D=a*(b*u+c*h)*h*h
    X=S.Poly(target*u**4*D**2-N**3*A**2,s,v)
    print(ids,min(X.coeffs()))
    assert min(X.coeffs())>0 and X.nth(0,0)>0 and X.degree(v)==10 and S.Poly(X.as_expr().coeff(v,10),s).eval(1)>0
polycheck([t,1,4],[t,1,1],(10+5*t)**3)
polycheck([1,1,t+3],[1,1,t],(10+5*t)**3)
polycheck([1,1,t],[1,1,t],(3*(t+2))**3)

# Part III: the same table with a smaller sixth mass, now for all t>0 (t itself is the variable)
def rowpos(w,d,target,sub,den):
 """Positivity of target*u^4*D^2-N^3*A^2 after t=sub(s), cleared by den(s)>0."""
 out=[]
 for ids in permutations(range(3)):
    i,j,k=ids;a,b,c=w[i],w[j],w[k]
    u=1+v;h=1+2*v
    N=a*b*u**2+a*c*h*h+b*c*v*v
    A=d[i]*(d[j]*h*h+d[k]*u*u)
    D=a*(b*u+c*h)*h*h
    e=S.together((target*u**4*D**2-N**3*A**2).subs(T,sub))
    num,dn=S.fraction(e)
    assert S.expand(dn)==S.expand(den**S.degree(dn,s)) if dn.has(s) else dn==1
    X=S.Poly(S.expand(num),s,v)
    assert min(X.coeffs())>0 and X.degree(v)==10
    assert S.Poly(X.as_expr().coeff(v,0),s).eval(1)>0 and S.Poly(X.as_expr().coeff(v,10),s).eval(1)>0
    out.append(min(X.coeffs()))
 print(*out)
 return out
T=S.symbols('T')
assert rowpos([T,1,4],[T,1,1],(5*(T+2))**3,s,1)==[2625,2625,124,124,1936,1936]
assert rowpos([1,1,T+3],[1,1,T],(5*(T+2))**3,s,1)==[124,124,124,124,468,468]
assert rowpos([1,1,T+3],[1,1,1],(5*(T+2))**3,s,1)==[125,125,125,125,500,500]
assert rowpos([1,1,T],[1,1,T],(2*(T+2))**3,1/(1+s),1+s)==[63,63,63,63,256,256]

print('ok')
