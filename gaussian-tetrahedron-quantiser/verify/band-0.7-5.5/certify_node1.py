"""Directed interval check of the 13 closed-form scalar evaluations at m=1.
Only elementary interval arithmetic, a finite alternating series, and a finite
continued fraction with proved endpoint bounds are used. No integration.
"""
import mpmath as mp
from closed_form import closed
iv=mp.iv
iv.dps=350
mp.mp.dps=360

def mid(x):return (mp.mpf(x.a)+mp.mpf(x.b))/2

def phi_cdf(x):
    # Symmetry, with all branch thresholds separated from the inputs.
    xx=mid(x)
    if xx<0:return 1-phi_cdf(-x)
    if xx<6:
        term=x; total=term
        # Integral of exp(-s^2/2), alternating after the largest term.
        for n in range(1,1001):
            term*= -x*x/(2*n)
            total+=term/(2*n+1)
        # First omitted term bounds the alternating tail for every x in this interval.
        rem=abs(term*x*x/(2*1001)/(2*1001+1))
        upper=mp.mpf(rem.b)
        total+=iv.mpf([-upper,upper])
        return iv.mpf(1)/2+total/iv.sqrt(2*iv.pi)
    # m(x) = 1/(x+1/(x+2/(...))); from I_n>0 and I_n/I_{n-1}<n/x.
    # Backwards interval recurrence encloses the exact infinite continued fraction.
    N=2500
    r=iv.mpf([0,mp.mpf((iv.mpf(N)/x).b)])
    for n in range(N-1,0,-1):r=n/(x+r)
    mills=1/(x+r)
    return 1-iv.exp(-x*x/2)*mills/iv.sqrt(2*iv.pi)

# Avoid cancellation in negative tails: return the tail directly, not 1-(1-tail).
def cdf(x):
    if mid(x)==mp.inf:return iv.mpf(1)
    if mid(x)==-mp.inf:return iv.mpf(0)
    if mid(x)>=0:return phi_cdf(x)
    x=-x
    if mid(x)<6:return 1-phi_cdf(x)
    N=2500
    r=iv.mpf([0,mp.mpf((iv.mpf(N)/x).b)])
    for n in range(N-1,0,-1):r=n/(x+r)
    return iv.exp(-x*x/2)/(x+r)/iv.sqrt(2*iv.pi)

def run():
    P=list(map(iv.mpf,['0','.08','.16','.25','.36','.48','.62','.8','1.05','1.4','2','3','5']))+[None]
    a,b,c,d=map(iv.mpf,['.152','.034','.594','.262'])
    caps=['.078668','.077766','.077070','.077524','.078177','.078513','.078240','.077124','.074944','.072511','.069792','.067914','.067615']
    for i,(p,q) in enumerate(zip(P,P[1:])):
        r,t=(1/p,iv.mpf(-1)) if q is None else ((p+q)/(1+p*q),(1-p*q)/(1+p*q))
        v=closed(r,t,iv.mpf(1),a,b,c,d,ctx=iv,cdf_fn=cdf)
        cap=iv.mpf(caps[i])
        assert mp.mpf(v.b)<mp.mpf(cap.a),(i,v)
        assert mp.mpf(v.a)>0,(i,v)
        width=mp.mpf(v.b)-mp.mpf(v.a)
        print(i+1,mp.nstr(mid(p),8),'inf' if q is None else mp.nstr(mid(q),8),mp.nstr(mid(v),24),'upper',caps[i],'interval_width',mp.nstr(width,3),'PASS',flush=True)
    # All scalar tails at this node are bounded by 5*P(Poi(6)>=41).
    from fractions import Fraction as Q
    from math import factorial
    tail=5*Q(6)**41/Q(factorial(41))/(1-Q(6,42))
    assert tail<Q(1,10**16)
    assert Q(1228,1000)+4*(Q(78668,10**6)+tail)<Q(15427,10000)
    assert Q(15427,10000)**2-1<Q(883,625)
    print('tail < 1e-16; W(e;U) < 1.5427; W(e;U)^2-1 < 1.37993 < 1.4128 < w^2: PASS')
    print('ALL 13 CLOSED-FORM ROWS PASSED')

if __name__=='__main__':
    import sys
    if not __debug__:sys.exit('run without -O: the checks use assert')
    run()
