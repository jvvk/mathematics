from itertools import combinations, product
from math import comb as C
assert __debug__
M=C(20,10)
print("D", [(k, ((C(k,10)-M)*C(20,k))//5%5)
            for k in range(10,20) if k!=15])
rows=[]
for r,x,y,z in product((1,-1),(1,-1),(0,1,-1),(0,1,-1)):
    a=(2*z-z*z)%5
    b=(-y**3+3*y*y-3*a*y)%5
    h=(-x**4+4*x**3-6*a*x*x-4*b*x)%5
    if (1+3*h+r*b+a-3*r)%5==0:
        rows.append((r,x,y,z))
        print("5",rows[-1],(h,b,a))

def coeff(J,k0=None):
    b=[0]*21
    if k0 is None: b[19:]=[-1,1]
    else: b[k0]=1
    for k in sorted(J,reverse=True):
        b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21))
    return b
def value(b):return sum(C(20,i)*b[i] for i in range(10,21))
K=[10,11,12,13,14,16,17,18]
sets=[]
for n in range(9):
 for J in combinations(K,n):
    b=coeff(J)
    if value(b)%361:continue
    V=''.join(t for t,ys in zip('ABCDEF',rows) if all(y==1 for i,y in zip([10,16,17,18],ys) if i in J))
    assert bool(V)==(not {17,18}<=set(J))
    sets.append((J,V))
    w={k:value(coeff(J,k))//19%19 for k in K if k not in J}
    print(J,V or '-',value(b)//361,[b[j]%19 for j in J], w)
assert len(sets)==12 and sum(not V for J,V in sets)==5
print('19: 12, incompatible: 5, compatible: 7')
# polynomial gcd over F19, ascending coefficients
def gcd(a,b):
    while b:
        while len(a)>=len(b):
            u=a[-1]*pow(b[-1],-1,19)
            for j in range(1,len(b)+1):a[-j]=(a[-j]-u*b[-j])%19
            while a and not a[-1]:a.pop()
        a,b=b,a
    return [x*pow(a[-1],-1,19)%19 for x in a]
def H(a,b):
    out=[7*C(9,i)*a**(9-i)*b**i%19 for i in range(10)]
    out[0]=(out[0]-5*a-2)%19
    out[1]=(out[1]-5*b)%19
    return out
print("gcds",gcd(H(0,1),[15,3]),gcd(H(0,1),[15,2]),gcd(H(0,1),H(-150,-30)))
u=7*2**9*pow(63*2**8-5,-1,19)%19
print("second",u,(15*60*3+12*(12-3*u))%19,(-8*15*16)%19)
