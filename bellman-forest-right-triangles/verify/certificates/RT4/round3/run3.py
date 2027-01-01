from reflect import *
from orders import orders,getrows
from transitions import cases,change
def block(m,a,b):
 print('start',m,flush=True)
 print('mode',m,a,b,cover(lambda k:assess(k,m),a*10**7,b*10**7,1000),flush=True)
if __name__=='__main__':
 for j in range(280,470,5):
    rows=getrows((j+2.5)/1000)
    print(j,rows,cover(lambda k:orders(k,conv(218)/100,rows),j*S//1000,(j+5)*S//1000),flush=True)
 for m,j in cases:change(m,(j-1)*10**7,(j+1)*10**7)
 for row in [(0,27800000,27827582),(1,27827584,28625582),(2,28625584,34719008),(3,34719010,35200000),(4,38200000,40400000),(6,40690000,46789912),(7,46789914,46821319)]:
    block(*row)
