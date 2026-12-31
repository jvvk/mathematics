import json,sys
from flint import nmod_poly
from sympy import factorint
from math import gcd,lcm
def analyze(a,k,p):
 P=nmod_poly(a,p)
 x=nmod_poly([0,1],p)
 # only consider simple factors not also dividing reciprocal
 R=nmod_poly(a[::-1],p)
 factors=P.factor()[1]
 orders=[]
 for f,j in factors:
    n=p**f.degree()-1
    for b in factorint(n):
        while n%b==0 and pow(x,n//b,f)==1:n//=b
    while j>1:
        n*=p;j=(j+p-1)//p
    orders.append(n)
 T=lcm(*orders)
 C=sum(min(i,p-i)*(k-min(i,p-i)) for i in range(p))
 for i,(f,j) in enumerate(factors):
    if j>1 or not R%f:continue
    t=T//lcm(*(orders[:i]+orders[i+1:]))
    if C>p*(k-1) and (t*(C-p*(k-1)))**2>C**2*p**f.degree():
        return True,(p,f.degree(),t)
 return False,T
if __name__=='__main__':
 for f in sys.argv[1:]:
    k=int(f[1:])
    p={10:5,12:6,14:7,15:5,16:8,18:9,21:7,25:5,35:7,49:7}.get(k,k)
    with open('direct'+str(k),'w') as out:
     for line in open(f):
        a=json.loads(line.split(' ',1)[1])
        ok,w=analyze(a,k,p) if p in [5,7,11,13,17,19,23,29,31,37,41,43,47] else (False,None)
        print(k,line[:9],ok,w)
        if not ok:out.write(line)
