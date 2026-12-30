"""Consistency checks, analytic constants and certificate margins."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from subprocess import check_output
from flint import arb
from arbitrary import bounds,positive as pos
def positive(a):return Q(str(pos(a)))
import quadrilateral as quad

P=arb.pi()
assert 3<P<arb(22)/7 and abs(P-arb(float('3.141592653589793')))<arb('3e-16')
assert P**2<10 and 3*arb(3).sqrt()/2<P
assert 1-P**2/200>3*P/10
assert Q(12,10)-Q(2,5)**2>1
assert Q(7,5)*Q(2,5)<Q(3,4)**2
assert Q(16,17)>(Q(7,10)+Q(1,4))**2
for s in (Q(1,16),Q(2,5)):
    assert (1+s-Q(866,1000))**2<s/(1+s)
assert Q(26,25)**2*Q(866,1000)<1
assert 1+Q(200,49)+Q(27,80)*25**2*Q(866,1000)**24<12
assert Q(12*26,2**25)<Q(1,100000)
assert arb(1).exp()<arb(11)/4
assert Q(1571,1000)**22/factorial(22)<Q(1,10**16)
assert Q(1571,1000)**23/factorial(23)<Q(1,10**16)
# Conservative binary64 error budget, in absolute units.
u=Q(1,2**53)
assert (81*3+70*3)*u<Q(6,10**14)
# Per Horner step at rounded u=z^2: propagated errors + parameter and rounding.
e=Q(0)
for j in range(20,1,-2):
    D=j*(j-1)
    e=(Q(5,2)*e+Q(2,10**14))/D+10*u
assert e<Q(3,10**14)
assert (e+Q(1,10**16))*4+Q(2,10**15)*4+10*u<Q(2,10**13)
assert 10*Q(6,10**14)+Q(2,10**13)<Q(1,10**12)
area_err=32*(Q(1,10**12)+110*u)
tan_err=area_err+32*(Q(3,10**12)+4*Q(12,10**14)+400*u)
assert tan_err+400*u<Q(1,10**9)
assert 32*Q(1,10**14)+80*4*u+Q(1,10**12)<Q(1,10**10)
print('Constants and rounding margins passed.')
assert positive([-1,-1,1,1])==Q(1,2)
assert positive([-1,0,2])==Q(2,3)
assert positive([-1,1,1,1])==Q(7,8)
assert positive([0,0,0])==0
def fast(n,d):
    row=check_output(['./certify',str(n),str(d)],text=True).split()
    return Q(row[2]),Q(row[3])
a,b=fast(4,30)
assert arb(str(float(a)))<quad.p<arb(str(float(b)))
ref=bounds(4,21)
assert arb(ref[0])<quad.p<arb(ref[1])
print('Both general codes agree with independent p4.')
rows=(Path(__file__).resolve().parent/'table.txt').read_text().splitlines()
assert len(rows)==21
last=last_hi=Q(13,100)
for i,line in enumerate(rows,5):
    n,d,l,h,nodes,leaves=line.split()
    assert int(n)==i and int(d)==(34 if i==5 else 30 if i<=11 else 29)
    a,b=Q(l),Q(h)
    assert last<a<b<1 and last_hi<b and b-a<Q(51,100000)
    assert b<1-Q(i,2**(i-1))
    last,last_hi=a,b
    r,s=map(lambda x: Q(str(x)),bounds(i,10 if i<=10 else 7))
    assert r<=b and a<=s
    x,y=fast(i,14)
    assert x<=b and a<=y
    print('%2d  %.6f  %.6f' % (i,(a*10**6).__floor__()/10**6,(b*10**6).__ceil__()/10**6))
print('All table intervals overlap the independent lower-depth checks.')
# The six-place table printed in the paper must be the outward rounding of table.txt.
import re
tex=(Path(__file__).resolve().parents[2]/'paper'/'note.tex').read_text()
body=tex[tex.index('\\begin{tabular}{rll'):tex.index('\\end{tabular}')]
printed={}
for line in body.splitlines():
    cells=[x.strip(' \\') for x in line.split('&')]
    if cells[0].isdigit():
        printed[int(cells[0])]=(cells[1],cells[2])
        if len(cells)>3 and cells[3].isdigit(): printed[int(cells[3])]=(cells[4],cells[5])
assert sorted(printed)==list(range(5,26)),sorted(printed)
for i,line in enumerate(rows,5):
    _,_,l,h,_,_=line.split()
    lo=Q((Q(l)*10**6).__floor__(),10**6); hi=Q((Q(h)*10**6).__ceil__(),10**6)
    assert (Q(printed[i][0]),Q(printed[i][1]))==(lo,hi),(i,printed[i],lo,hi)
print('The paper table is the outward six-place rounding of table.txt.')
