"""Constants for the optional five-count bound in REPORT.md."""
from flint import arb,ctx
ctx.prec=96
def q(v):return arb(str(v))
def check():
    lo=q('.5135');hi=q('.537')
    h=q('.043');S=q('.999')
    t=q('.436');b=q('.57')
    s=q('.225');r=q('.4')
    assert q('.375').tan()<r
    Dmax=q('1.074')**2+q('.006')**2
    M=1/lo;Z=4*q('.0435')/q('1.027')**2
    J=2/S/(1+t*t)
    # endpoint signs and slope
    assert 2*(4*lo*lo-1).sqrt()/lo+2/S-4/(1+b*b)<0
    assert 2*(4*hi*hi-1).sqrt()/hi+2-4/S/(1+t*t)>0
    assert 2/(r*hi*hi)>17
    assert 8*(lo-h)/(1+b*b)**2>q('2.14')
    assert 2*M*h*h*Z/s+2*J*J*b<4
    # spans, slopes, force balance
    assert J+M/s+h*Z<q('10.5')
    assert J+h*h*Z/s+h*M<q('1.8')
    assert 4*hi/s<q('9.6') and Dmax*h*h*Z/s<q('.002')
    assert 2*q('1.52')*q('10.5')+q('.104')*(q('9.6')+1/S)<q('33.1')
    assert 2*q('1.52')*q('1.8')+q('.104')*(q('.002')+1/S)<q('2.14')*q('2.62')
    assert q('33.1')+4*q('2.62')<17*q('2.62')
    assert q('2.62')*(q('10.5')+q('1.8'))<33
    assert (2*33*q('.085')+3)/2<5
    assert q('.997')*2*q('.68')*q('.396')-q('.003')+q('.997')*q('.396')**2 > q('.604')**2
    print('five-count and arm bounds OK')
if __name__=='__main__':check()
