"""Claude's own elimination chain for type (d) by pseudo-division (independent of Codex's resultants)."""
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sympy as s, time, pickle
x,y,t,l=s.symbols('x y t l')
h=(5+t)*x/(1+x); m=h/x-1-t; k=6*y*y*x/(1+y*y*x); n=2*y-k/(x*y)
p=l-1; q=t+y; D=t*l+y; r=(D-p*m)/h
A1=(t+y)*k; A2=(t-n)*h+(m-t)*k
exprs=dict(B=(1-t)*(1+2*t)+(t+y)*(2*t-y+l*(t-2*y)), P=p*n+r*k-D, T=p**2/x+q**2/((1-t)*h)+2*r*D-D**2,
           Y2=(A1*(1+l)+A2)*(1-t)*h*(D-r)-3*(A1+A2)*q)
ND={}
for kk,e in exprs.items():
    N_,D_=s.cancel(s.together(e)).as_numer_denom(); ND[kk]=(s.expand(N_),s.factor(D_))
    print(kk,'denominator',ND[kk][1])
Bn,Pn,Tn,Y2n=[ND[kk][0] for kk in ('B','P','T','Y2')]
OK=[x,y,y+1,2*y-1,t-1,t+5,t+y,t-2*y,1+x,1+y*y*x]
def strip(a):
    c,fl=s.factor_list(a); keep=1; drop=[]
    for f,e in fl:
        if any(s.simplify(f-g)==0 or s.simplify(f+g)==0 for g in OK): drop.append((f,e))
        else: keep*=f**e
    return s.expand(keep),c,drop
steps={}
def pstep(name,a,b,var):
    Q,R=s.pdiv(a,b,var); d=s.degree(a,var)-s.degree(b,var)+1; lc=s.LC(s.Poly(b,var))
    assert s.expand(lc**d*a-Q*b-R)==0
    F,c,drop=strip(R)
    steps[name]=dict(a=a,b=b,var=var,d=d,lc=s.factor(lc),Q=s.expand(Q),R=s.expand(R),F=F,c=c,drop=drop)
    print(name,'lc',s.factor(lc),'d',d,'drop',drop,'c',c,'F terms',len(s.Poly(F,x,y,t,l).terms()),flush=True)
    return F
F=pstep('F',Pn,Bn,l); G=pstep('G',Tn,Bn,l); I=pstep('I',Y2n,Bn,l)
print('deg G in x',s.degree(G,x))
J=pstep('J',F,G,x); L=pstep('L',I,G,x)
t0=time.time()
PJ=s.Poly(J,t,domain=s.QQ.frac_field(y)); PL=s.Poly(L,t,domain=s.QQ.frac_field(y))
u,v,g=PJ.gcdex(PL) if hasattr(PJ,'gcdex') else s.gcdex(PJ,PL)
print('gcdex',time.time()-t0,'gcd',g,flush=True)
u=u.as_expr(); v=v.as_expr()
den=s.lcm(s.denom(s.together(u)),s.denom(s.together(v)))
U=s.expand(s.cancel(u*den)); Vv=s.expand(s.cancel(v*den)); R0=s.expand(s.cancel(den*g.as_expr()))
assert s.expand(U*J+Vv*L-R0)==0
c,fl=s.factor_list(R0); print('R0 deg',s.degree(R0,y),'content',c)
for f,e in fl: print('   ',e, f if s.degree(f,y)<=2 else ('deg %d'%s.degree(f,y)), 'roots>1/2', s.count_roots(f,s.S.Half,s.oo))
print('U terms',len(s.Poly(U,y,t).terms()),'V terms',len(s.Poly(Vv,y,t).terms()),'max coeff digits',max(len(str(abs(co))) for co in s.Poly(U,y,t).coeffs()+s.Poly(Vv,y,t).coeffs()))
pickle.dump(dict(ND=ND,steps=steps,U=U,V=Vv,R0=R0,J=J,L=L,G=G),open(os.path.join(HERE,'chain.pkl'),'wb'))
