import math, random
LIM=4*10**6
sv=bytearray([1])*(LIM+1); sv[0]=sv[1]=0
for i in range(2,int(LIM**.5)+1):
    if sv[i]: sv[i*i::i]=bytes(len(sv[i*i::i]))
# independent exception count: N<=8e6?  n=(N-1)/2<=LIM -> N<=8e6
exc=[];uniq=0
for N in range(3,2*LIM+1,8):
    c=0;a=1
    while a*a<N:
        if sv[(N-a*a)//2]: c+=1
        a+=2
    if c==0: exc.append(N)
print('exceptions N<=%d:'%(2*LIM),exc)
primes=[p for p in range(3,20000) if sv[p]]
def leg(a,p):
    a%=p
    return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
random.seed(1)
rat=[];xs=[];ys=[]
for _ in range(400):
    n=random.randrange(10**6,2*10**6)//4*4+1
    N=2*n+1
    S=2.0
    for p in primes: S*=1-leg(N,p)/(p-1)
    R=0;k=0
    while 2*k*(k+1)<n:
        m=n-2*k*(k+1)
        if sv[m]: R+=(4*k+2)*math.log(m)
        k+=1
    rat.append(R/(S*n)); xs.append(S); ys.append(R/n)
import statistics as st
print('mean R/(S n)',st.mean(rat),'sd',st.pstdev(rat),'min',min(rat),'max',max(rat))
mx,my=st.mean(xs),st.mean(ys)
cor=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/(len(xs)*st.pstdev(xs)*st.pstdev(ys))
print('corr(S, R/n)',cor,'S range',min(xs),max(xs))
