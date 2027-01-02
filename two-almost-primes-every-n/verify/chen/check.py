if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from fractions import Fraction as F
from math import factorial as fac
def exp(x):
    x=F(x)
    assert 0<=x<=60
    return sum(x**i/fac(i) for i in range(250))
err=F(1,10**40)
assert 2*F(60**250,fac(250))<err
def E(x):return exp(x)+err
def log(x):
    t=(x-1)/(x+1)
    assert 1<=x<=4
    return sum(2*t**i/i for i in range(1,81,2))
U=10**20
n=10**5
g=F(sum(U//i for i in range(1,n+1)),U)-16*log(F(2))-log(F(n,2**16))
assert 4*F(3,5)**81/81<F(1,10**18)
assert g-F(1,n)-F(17,10**18)>F('.5772') and g+F(n,U)<F('.57723')
assert F('1.781')<exp('.5772') and E('.57723')<F('1.7815')
print('1.781 < exp(gamma) < 1.7815')
L=18106
l=F('9.805')
assert L<exp(l) and E(9)<L and E('8.6')<F('.3')*L and E('9.1')<F('.99')*L
assert E('0.69')<2 and exp('.70')>2
assert E(22)<4*10**9 and E(15)<4*10**6<exp('15.3')
assert F('.0165')*L>F('152.3')+15*l-F('.69')
assert F('.004')*L>7*l
assert F('.3')**8*L**3>1
assert 150*l<F('.1')*L
assert F('.3')*L/(F('4.1')*5*l)>F('2.5')*l+F('1.3')
assert 2/exp('1.3')+F('.0024')/F('.3')**4/L<F('.7')
assert F('.99')*L/(F('4.1')*F('7.5')*l)>6*l
assert F(2,L)+F('.38')/F('.99')**5<F('.5')
print('levels and character bounds OK')
assert E('.00199')<F('1.002') and F('.268')/F('.00199')*L+2<140*L
assert F('1.00001')/F('.997')+F('.3')*L/exp(F('.0009')*L)<F('1.005')
assert 2*F('0.841')/(1810**3-F('0.841'))+F(1,10**12)<F(3,10**10)
assert F('0.841')/(22**3-F('0.841'))<F('.00008')
assert 1+F('0.000081')+F('0.000081')**2<F('1.0001')
assert F('1.5')*3*(1+5*l)*140*11**2*F('1.3')*F('1.002')/L**3<F('.00001')
assert F('1.5')*140*140*F('1.002')/L**2<F('.00009')
assert 74*(32+F('.01'))/L**2+(F('4.5')*(1+8*l)+10)/L**3<F('.00001')
assert F(16*L,L**150)+F(8,130*L**7)<F(2,L**5)
assert L>130**2
assert F('.0108')/exp('.41')<F('.0072') and F('.0108')/exp(1)<F('.004')
assert F('.0108')*3/F('4.835')/exp('2.835')<F('.0005')
assert F('3.563')/F('4.835')*(1+F('1.835')**2/4-F('1.835')**3/(6*F('2.835')))+F('.004')<F('1.2')
print('distribution and bin constants OK')
s=sum(F('3.06')**i/(i*fac(i)) for i in range(1,31))+2*F('3.06')**31/(31*fac(31))
assert s<F('8.65')
assert F('3.4')+F('1.00001')*(s+F('.22'))+F('1.875')<F('14.2')
assert F(1,1)/exp(F(137,5)-F('14.2'))<F('.0000021')
assert exp('3.4')>F('1.782')*F('15.3')*F('1.001')
assert 2*10**15<1150**5 and F('.15')/F('.69')<F('.22')
assert F(1,1)/(F('1.782')*F('15.3')*F('1.001'))>F('.029')
assert F('.0000021')/F('.029')<F('.0001')
assert F(3*5*9*11,5*7*11*13)>F('.29')
assert F(2,1)/(F('.29')*2154)<F('.0033')
assert 2154**3<100000**2 and 5400**3<400000**2
assert F(10,9)/631<F('.002')
assert F(20,19)/315<F('.0034')
print('pre-sieve and exceptions OK')
# Loose inequalities used in the proof, with power tails replaced by (3).
assert 2*F(1,2000)/15<F('.00008')
t=F(1,4*10**6-2)
assert F('.00008')+F('.000002964')/15+3*t<F('.000081')
delta=F('.841')/905**3
assert F(10,1)*(1-delta)/F('1.782')>5
assert (1+delta)/(1-delta)/(1-F(1,10**9))**10<F('1.0001')
assert 2*(1+delta)/(1-delta)/(1-F(1,10**9))<F('2.001')
assert F('1.00001')*(1+F(1,905))*2<F('2.01')
assert 1-F('2.01')*5/19>F('.45')
assert 2*F('2.001')*(1+delta)/(F('1.781')*F('.05')*(1-F(2,400000)))<50
assert 50/(F('.45')*400000)+F(2,L**100)<F('.0004')
assert F('3.563')/F('1.835')+F('.0108')<2
assert F('3.563')/3*(1+F('.835')**2/4)+F('.0108')<2
assert F('.00015')*2/F('2.5')<F('.0002')
assert (F('.00008')+F(5,L**5))/F('2.5')<F('.0001')
assert F('.00001')+F('.00009')+F(1000,L**145)<F('.00015')
assert F('.004')*F('2.5')==F('.01')
print('density, Selberg and remaining error allowances OK')
