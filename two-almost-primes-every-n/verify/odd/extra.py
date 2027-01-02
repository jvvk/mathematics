if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from constants import *
# The analytic checks not involving a prime loop. All decimals are Fractions.
def D(x):return F(x)
A=D('1.5'); C=D('1.93')
assert D('.21')+D('.01')/A<D('.22')
assert (U(D('1.215'))-log(pi))/2+1/D('2.43')+1/D('1.43')<D('.5')*C
assert exp(D('8.5'))>4800
assert (1+100*D('1.001')**2/4800)*(F(1,3)+A*A/243-F(1,18))/(2*pi)<D('.055')
assert D('1.001')**2*100*(A*A+2)<1000
assert 500/exp(43)<D('.00001') and 4/exp(14)<D('.00001')
assert D('1.415')+2*30/(D('.69')*exp(F(29,6)))+1/exp(4)+30/(D('.69')*exp(14))<6
assert exp(3)>20 and (F(20,18)*2)**2*F(20,19)<9
assert U(2+D('.1')/D('8.5'))<1
assert E(14)<1203000 and 32/exp(16)<D('.0001')
assert F(3,3**27*27)<F(1,10**13)
# (13), including rounding slack
assert U(F(25,4))+1/exp(1)<D('2.21')
assert exp(D('4.655'))>104 and E(D('.02'))<D('1.021')
assert F(104,191)>D('.54')
assert E(D('.196'))<D('1.22')
assert D('2.3')+D('1.22')*(U(49)/2+1)/104+D('.01')<D('2.5')
assert D('2.41')*D('2.21')/A*(D('1.021')+F(1,3))+D('1.021')*D('4.5')/(104*A*18)<5
assert D('1.021')/3<D('.341') and E(F(1,4000))/3<D('.34')
assert 2/D('.54')+D('.4')*D('.34')/D('.096')+D('2.5')<8
assert sum(U(p) for p in list(primes(47))[1:])<46
assert D('6.25')+(2+1000/exp(50))/(D('.09')*190)<D('6.4')
assert D('.174')*D('6.4')+D('.055')*16/(D('.09')*190)<D('1.2')
assert D('6.4')*D('.4')+D('1.2')/190<D('2.57')
assert E(D('.61'))*(1+D('.694')/190)<2
assert 2*(D('.4')*8*D('2.57')/C+D('2.57')*24/6/190)<10
# Uniform final stage
assert exp(39)>10**16
assert 1/exp(39)*400**2*4<D('.000001')
assert U(2+F(1,2)/log(4))+F(1,2)<D('1.4')
assert 2*E(D('2.8'))*D('1.4')**19/factorial(19)<F(3,10**13)
assert exp(32)**2>10**26
assert 10*80000**2*10**13<10**26
assert exp(40)**2>10**34 and 10*80000**3*10**13<10**34
assert E(D('.58'))<2
assert D('1.415')**2>2
print('additional comparisons checked')
# Count of representations from the certified weighted margin
assert 2 + (sum(Q//i for i in range(1,10001))+10000)*F(1,Q)-log(10000)<D('2.58')
assert E(D('.58'))*(1+F(2,3)/exp(D('1.5')))<D('2.1')
assert 330*D('.0024')*8 > 3*D('2.1')
