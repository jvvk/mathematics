"""Exact arithmetic for the rotation estimates in Proposition 15 of paper/note.tex. Python 3."""
import signal
from fractions import Fraction as F
signal.alarm(10)
def b(q,x): return (1-x)/(1+(q*q-1)*x)
def D(q): return (q*q+1)*(q+1)
def n(q): return q**6+q**4+q**3+q**2+1
def step(q,t,x): return F(71,1000)-b(q,x)/2-F(t+4,D(q))
def milli(x):return F(x,1000)
def chk(p):
    if not p: raise ValueError("bound failed")
q=23
chk(n(q)==148328427 and D(q)==12720)
chk(F(n(q),q**6)<F(101,100))
chk(F(99,100)/(1+F(99,100*q))>F(94,100))
chk(F(5,q*q)<F(4,100))
chk(1/(1+F(45,100)*(q-F(1,q)))<F(9,100))
chk(F(2*(q+6),D(q))<F(5,1000))
chk(b(q,milli(440))<milli(3))
chk(7*(milli(142)*n(q)+8)<milli(997)*n(q))
chk(4*(milli(142)*n(q)+8)<milli(569)*n(q))
chk(F(q*(q**4+q*q+1),q**6)<3*milli(21))
chk(milli(42)>F(1,q+1))
m=(3*n(23)+99)//100
for t in range(56):
    f=F(3,4) if t<30 else F(4,5)
    chk(step(23,t,f*milli(30))>milli(30))
    m=-(-m*f.numerator//f.denominator)
    if t in (29,55): print('q=23, after',t+1,'rounds, retained',m)
chk(m==4)
q=25
chk(F(3,4)**(4*q-11)*F(31,1000)*q**6<1)
chk(F(3,4)**4*F(26,25)**6<1)
chk(step(25,100,F(3,4)*milli(30))>milli(30))
for q,t in ((23,66),(25,100)):
    for a,c in ((21,25),(25,31),(31,37),(37,42),(30,36),(36,40),(40,42)):
        y=step(q,t,milli(a))
        chk(y>milli(c))
        print('q=%d t=%d x=%.3f lower bound %s > %.3f'%(q,t,a/1000,y,c/1000))
print('PASS')
