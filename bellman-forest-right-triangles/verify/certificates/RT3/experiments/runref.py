from reflect import *
from orders import orders,getrows
def ranges(m,l,b):
 print(m,l,b,cover(lambda k:assess(k,m),l*S//10**6,b*S//10**6),flush=True)
if __name__=='__main__':
 for j in range(280,470,5):
    rows=getrows((j+2.5)/1000)
    print(j,rows,cover(lambda k:orders(k,conv(217)/100,rows),j*S//1000,(j+5)*S//1000),flush=True)
 for row in [(0,278000,278250),(1,278300,286200),(2,286300,347150),(3,347250,352000),(4,383000,404000),(6,407000,467850),(7,467950,468210)]:
    try:ranges(*row)
    except Exception as e:
        import traceback
        print('failed',row,traceback.extract_tb(e.__traceback__)[-1],e,flush=True)
