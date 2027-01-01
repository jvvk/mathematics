from asym import run as direct
from slverify import run as mirror
from extra import compare
from values import I,show,degrees,atan,conv
from round1.verify import I as Box,S
assert __debug__
a=52030*S//100000;b=521*S//1000
print('direct',show(degrees(atan(I(a))),6),direct(a,b),flush=True)
print('comparison',compare(Box(a,b)),flush=True)
a=46822*S//100000;b=469*S//1000
print('reflections',show(degrees(atan(I(a))),6),mirror(a,b),flush=True)
