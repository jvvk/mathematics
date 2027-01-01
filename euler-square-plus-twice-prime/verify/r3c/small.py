from math import isqrt
M=1000000
p=bytearray([1])*(M+1)
p[:2]=b'\0\0'
for i in range(2,isqrt(M)+1):
 if p[i]:p[i*i::i]=bytes((M-i*i)//i+1)
MEANS={100:1.75,1000:3.98,10000:9.11,100000:22.17,1000000:56.65}
for b in [100,1000,10000,100000,1000000]:
 r=[sum(p[(n-a*a)//2] for a in range(1,isqrt(n)+1,2)) for n in range(3,b+1,8)]
 assert [8*i+3 for i,x in enumerate(r) if not x]==[3] and min(r[1:])>=1,b
 assert round(sum(r[1:])/(len(r)-1),2)==MEANS[b],b
 print(b, 'exceptions', [8*i+3 for i,x in enumerate(r) if not x], 'min,mean,max beyond 3',min(r[1:]),sum(r[1:])/(len(r)-1),max(r))
for n in (3,11,19,27,43):
 print(n,[sum((n-a*a)%l!=0 for a in range(l)) for l in (3,5,7,11,13,17,19)])
