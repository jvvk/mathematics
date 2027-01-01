"""Check the worked scalar example in the report."""
from witness import *
p,v,b,x,ev=calc("4.7")
assert b==[Branch((1,1),-1,'A',(),0)]*2
assert abs(x[0]-Q('0.5259033319545949556'))<Q('1e-17')
m=x[0]
assert x[1].contains(0)
_,c,rows=system(p,b,x,True)
d=rows[0].d[0];e=rows[0].u[1]
s=sqrt(4*m*m-1);q=(m-p.C)/p.S;y=p.b-2*q.atan();r=s.atan()
for t,h in [(s,d),(q,e)]:
    close(p.k(h)+t/p.a*p.j(h)-2*p.k(1-h))
close(s/m+1/p.S-2/(p.S*(1+q*q))-p.aa*(4*m/s*p.k(d)+p.k(e)/p.S))
u=p.a*(1-d);w=p.a*(1-e)
def D(t,h):return h-h.sin()+t*(1-h.cos())
def C(h):return 2*(h-h.sin())
close(2*(s+q+y-r-D(s,p.a*d)-D(q,p.a*e)-C(u)-C(w))-v)
arc=y-r-2*p.a-u-w
for t,z in [(d,'.169747700555579328'),(e,'.127307759618859123'),(arc,'.0072114852221738832')]:
    assert abs(t-Q(z))<Q('1e-17')
print('4.7 degree check',d,e,arc)
