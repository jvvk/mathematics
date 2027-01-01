from fractions import Fraction as Fr
# section 4 savings
u=Fr(79,100);P=Fr(47,100);K=Fr(252,1000)
print('pointwise (11) margin per z:',u-3*K)
f1=lambda z:2*u*z+K*(1-4*z); f2=lambda z:2*u*z-P*(Fr(40,9)*z-1); f3=lambda z:2*u*z-P*(6*z/(1+z)-1)
print([f1(Fr(0)),f1(Fr(9,40))],[f2(Fr(9,40)),f2(Fr(7,20))],[f3(Fr(7,20)),f3(Fr(1,2))])
print('deriv f3 at .35 lower bound',2*u-P*6/(Fr(135,100))**2)
print('below half',u-P,'(1) err',P+u-1,'char err',2*u-P)
print('divisor version: K/2',K/2,'< u*.225',u*Fr(9,40))
# if only Jutila sigma>=4/5 were available (a=40z/9 on [.2,.225])
g=lambda z:2*u*z+K*(1-Fr(40,9)*z)
print('fallback with 40z/9 on [.2,.225] (B):',g(Fr(1,5)),g(Fr(9,40)),' pointwise',u-K*Fr(3,4)*Fr(40,9))
# section 5
for xi,kap in [(Fr(1,100),Fr(1,10**6))]:
    print('xi',xi,(2+xi)*K+10*kap/xi<Fr(515,1000),(1+xi)*Fr(3,8)*(5*K+2*kap)<Fr(48,100), float((1+xi)*Fr(3,8)*(5*K+2*kap)))
print('exponent',Fr(999,1000)-Fr(515,1000),'/',Fr(48,100),'=',(Fr(999,1000)-Fr(515,1000))/Fr(48,100))
# D values
for A,A0 in [(Fr(518,100),Fr(454,100)),(Fr(399,100),Fr(3156342,10**6)),(Fr(7999,1000),None)]:
    D=1/A; print('A',A,'D',D,float(D),'D<=.251',D<Fr(251,1000),'D<=K',D<=K,'1-D',1-D,float(1-D), 'A0*D',A0 and float(A0*D))
# section 7
P=Fr(45,100)
print('7/8: pointwise z in [1/8,1/5]:',[z-P*(4*z-Fr(3,8)) for z in (Fr(1,8),Fr(1,5))])
K=Fr(3,10)
print(' [.2,.225]: pt',[z-K*3*z for z in (Fr(1,5),Fr(9,40))],'ms',[2*z+K*(1-4*z) for z in (Fr(1,5),Fr(9,40))])
print(' [.225,.35]:',[2*z-P*(Fr(40,9)*z-1) for z in (Fr(9,40),Fr(7,20))],' [.35,.5]:',[2*z-P*(6*z/(1+z)-1) for z in (Fr(7,20),Fr(1,2))])
print(' fallback a=40z/9 on [.2,.225], K=.30 ms:',[2*z+K*(1-Fr(40,9)*z) for z in (Fr(1,5),Fr(9,40))])
