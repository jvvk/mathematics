import sys
sys.path.append('round1')
from examples import tangent,atan,degrees,show,conv,I,root
import verify2,capverify
def convert(k):return verify2.I(k.l,k.h)
if __name__=='__main__':
    for k in [conv(497)/1000,conv(627)/1000,I(670790577990000,670790578000000)]:
        print('angle',show(degrees(atan(k)),7))
    for t in [27,28,29,30,31,32,33,34]:
        k=convert(tangent(t))
        print(t,'direct',show(verify2.test(k,False),8) if t>=30 else '-','both',show(capverify.verify(k),8) if t<=32 else '-')
    from slverify import checksl
    from examples import I as old
    print('slant endpoint',show(degrees(atan(conv(469)/1000)),6))
    print('slant transition',show(degrees(atan(old(496499011030000,496499011050000))),6))
    print('26 both',show(checksl(convert(tangent(26))),8))
