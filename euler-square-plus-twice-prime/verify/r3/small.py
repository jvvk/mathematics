from math import isqrt
X=10**6
s=bytearray([1])*(X//2+1)
s[:2]=b'\0\0'
for i in range(2,isqrt(X//2)+1):
    if s[i]:
        s[i*i::i]=bytes(1+(X//2-i*i)//i)
counts=[]
for n in range(3,X+1,8):
    counts.append(sum(s[(n-a*a)//2] for a in range(1,isqrt(n)+1,2)))
print('N=3,11,...,123:',counts[:16])
assert counts[:16]==[0,1,1,1,3,1,1,3,1,2,4,2,1,4,2,2]
expected={100:(13,21,7),1000:(125,494,16),10000:(1250,11384,25),100000:(12500,277089,26),1000000:(125000,7080832,26)}
for x in (100,1000,10000,100000,1000000):
    c=counts[:(x+5)//8]
    ex=[8*i+3 for i,v in enumerate(c) if not v]
    assert (len(c),sum(c),c.count(1))==expected[x] and ex==[3],(x,ex)
    print(x,len(c),sum(c),c.count(1),ex)
