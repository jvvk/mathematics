from asym import *
from values import show,convert,atan,degrees,tangent
assert __debug__
lo=558*S//1000;hi=559*S//1000
for j in range(27):
 for l in [lo,hi]:
    v=cap(I(l));w=zig(I(l))
    assert v<w if l==lo else v>w
 m=(lo+hi)//2;v=cap(I(m));w=zig(I(m))
 if v<w:lo=m
 elif v>w:hi=m
 else:break
print('k bracket',lo,hi,'units 1e-15')
from examples import I as old
print('angle',show(degrees(atan(old(lo,hi))),6))
for i in [521,520,556,564]:print(i,show(degrees(atan(old(i*S//1000))),6))
for t in [28,29]:
 print(t,show(cap(convert(tangent(t))),8))
