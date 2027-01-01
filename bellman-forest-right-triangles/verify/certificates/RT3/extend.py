from check import *
from verifyband import test
from reflect import assess
import slope
def upper(k):
    assert slope.test(k)<conv(869)/1000
for f,l,u in [(lambda k:verify(k,'D1'),232000,233210),(test,343360,343400),(test,346900,346950),(upper,511340,511500),(lambda k:assess(k,3),352000,352740),(lambda k:assess(k,4),380260,382000)]:
    print(l,u,cover(f,l*10**9,u*10**9,1000),flush=True)
