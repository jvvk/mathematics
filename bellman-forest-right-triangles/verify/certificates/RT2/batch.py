from verify2 import *
def go(l,u):
 try:test(I(l,u));return 1
 except AssertionError:
    if u-l<=S//10**7:raise
    m=(l+u)//2
    return go(l,m)+go(m,u)
if __name__=='__main__':
 for j in range(577,700):
    print(j,go(max(57735*S//100000,j*S//1000),(j+1)*S//1000),flush=True)
 assert 57735**2*3<10**10
 for j in (67079057799,67079057800):
    k=conv(j)/10**11;h=solve(k);sb=param(k,h)[3];s=k/root(1+k*k)
    assert sb>s if j%2 else sb<s
 print("PASS transition and entire gap")
