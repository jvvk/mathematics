from drange import *
from orders import orders,getrows
brackets=[2332126,2477968,2985671,3245519,3422306,3433567]
if __name__=='__main__':
 for j in range(230,350,5):
    wt=getrows((j+2.5)/1000)
    print('early',j,wt,cover(lambda k:orders(k,conv(218)/100,wt),j*S//1000,(j+5)*S//1000),flush=True)
 for i,(lo,hi) in enumerate(zip([2332099]+brackets,brackets+[3469500])):
    print('D',i-1,lo+1,hi,cover(lambda k:test(k,i-1),(lo+1)*10**8,hi*10**8,1000),flush=True)
