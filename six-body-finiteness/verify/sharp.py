from sympy import Poly, symbols, Rational as F,binomial
r=symbols('r')
def check(p,l,h):
    a=Poly(p,r)
    n=a.degree()
    co=Poly(a.as_expr().subs(r,l+r*(h-l)),r)
    for i in range(n+1):
        k=sum(co.nth(j)*binomial(i,j)/binomial(n,j) for j in range(i+1))
        if k<=0: return False
    return True
def verify(P,z,cut):
 u,v,k=map(F,P)
 z=F(z)
 T=(1+z*z)/(1-z*z);U=(1+z*z)/(2*z)
 b=r**3/2
 def tg(w):
    d=(1-2*b/w**3)/(3*w**2)
    return w+b/w**2+d*(1-w**3),d
 a,d=tg(u);c,e=tg(v); t=d*T*T+e*U*U
 B=a+k*T;C=c-k*U
 D=F('3.96')*(1+b)/9
 E=2*D*(B+C)-B*C-2*k*D
 F0=k*(2*D*(B+C)-B*C)-D*((B-C)**2+k*k)
 g=3*r/2+t*(1-r**3)
 s2=(1+b)*(r**3+F(1,2))*(1+2*r*t**2)
 cut=F(cut);end=F('.88')
 ok=[check(p,0,end) for p in [C,4*D-C,E]]
 ok+= [check(1-r**3-3*t*r**2,0,cut)]
 ok+= [check(E*g+F0-D*g**2,0,cut)]
 ok+= [check(r*s2*E**2-(D*s2-r*F0)**2,cut,end)]
 assert all(ok), (P,z,ok)
 print(P,z,ok)
for P,l,h in [(['1.41','3','.34'],'.12','.2'),(['1.4','2','.09'],'.2','.5')]:
 for z in (l,h):
    verify(P,z,'.55' if z=='.12' or P[1]=='2' else '.62')
