"""Small negative controls for the policy and scoring conventions."""
from fractions import Fraction
from check import profile_histogram, analytic

def actual(word):
    h = profile_histogram(3,4,word)
    return Fraction(sum(k*v for k,v in h.items()),24**3)

a, b = actual((0,1,2,0)), actual((0,1,2,2))
assert a > b, "Reversing the second round must lose in this example"
assert a == analytic(3,(0,1,2,0))
assert a != Fraction(4,5)*analytic(3,(0,1,2,0)), "Replacing m+1 by m must fail"
assert a != 4+3+2+1, "Scoring only by current local rank must fail"
print("Three negative controls detected. Direct totals for ABCA and ABCC:",a,b)
