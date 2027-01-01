from hh import *
import json,sys
from math import isqrt
from itertools import product
# convex interpolation of scaled vectors with exact Bernstein coefficients
D=10**6
cap="--cap" in sys.argv
def rows(k,f,row,k0,f0):
 p,w,z,u,T,h=row;W=w+z
 # k,f integer scaled D; multiply vectors by k/D * D^3
 r=D*D;R=k*k+r
 l=[(w*R*f,w*R*D),(z*R*f,z*R*D),(h*k*r,h*r*D),(p*k*r,p*k*k*D),(u*k*(r+k*f),u*k*(f-k)*D),(W*(k-f)*r,-W*(D*r+f*k*D)),(0,-T*k*r)]
 b=[(u*R*f,u*R*D),(p*k*r,p*D*r),(h*k*r,h*k*k*D),(W*k*(r+k*f),W*k*(f-k)*D),(u*(k-f)*r,-u*(D*r+f*k*D)),(0,T*k*r-R*D*(p+h))]
 # lower bounds sqrt(1+f^2), sqrt(1+k^2/9) by tangents at f0,k0; multiply numerator/den to avoid rounding
 e=isqrt(r+f0*f0)+1;d=3*(isqrt(9*r+k0*k0)+1)
 g=9*r+k*k0
 if cap:
    L=lambda t:95139000+39*(t-662000)
    g=(2*L(k0)-L(k))*10**8;d=L(k0)**2//D
    # ratio g/(d*D) must be rounded down
    d+=1
 return np.array([*[a for pair in l+b for a in pair],k*r*((p+h)*e*D+(W+u)*(r+f*f0))*g//(d*e*r)],dtype=object)
def test(k,f,a,b,V):
 # evaluate weighted vectors at (i/3,j/2) for bilinear interpolation of masses
 assert a%6==0 and b%6==0
 data=np.array([[rows(k+i*a//3,f+j*b//2, sum(V[m,n]*(i if m else 3-i)*(j if n else 2-j) for m,n in product(range(2),repeat=2)),k+a//2,f+b//2) for j in range(3)] for i in range(4)],dtype=object)
 # cubic Bernstein controls times 6, quadratic times 2
 data=np.array([[6,0,0,0],[-5,18,-9,2],[2,-9,18,-5],[0,0,0,6]],dtype=object)@data.reshape(4,-1)
 data=(np.array([[2,0,0],[-1,4,-1],[0,0,2]],dtype=object)@data.reshape(4,3,-1)).reshape(12,-1)
 for v in data:
    M=v[-1]-300;assert M>0 and all(type(t)==int for t in v)
    for side,arr in enumerate([v[:14],v[14:-1]]):
        for i in range(0,len(arr),2):
            X=Y=0
            for j in range(i,len(arr),2):
                X+=arr[j];Y+=arr[j+1]
                if i==0 and j<len(arr)-2 or not side and i>2 and j==12:continue
                assert X*X+Y*Y<M*M,(k,f,a,b,side,i,j)
def zig(k):
 # both signs for parallelogram, scaled y=1
 a=k/3; r=1/k; R=r+k;c=1/rt(1+k*k);s=k*c
 d=rt(1+a*a);G=3+k*a
 # generator (2,0),(1, +/-a)
 for h in [a,-a]:
    for U,V in [(1/d,-h/d), (c,s),(-s,c),((c+s*h)/d,(s-c*h)/d),((s-c*h)/d,(-c-s*h)/d)]:
        ns=[(U+k*V,k*U-V),(-U+r*V,r*U+V),(-R*V,-R*U)]
        def mx(v):return I(max(max(x.l,-x.h) for x in v))
        assert mx([2*i for i,j in ns])+mx([i+h*j for i,j in ns])>G,(k,h,U,V)
if __name__=='__main__':
 generate='--make' in sys.argv
 name='cap3.json' if cap else 'near.json'
 weights={} if generate else json.load(open(name))
 def w(k,f):
    key=str(k)+','+str(f)
    if generate and key not in weights:weights[key]=get(min(k/D,.999999),max(f/D,.000001))
    vals=weights[key]
    assert min(vals)>=0 and all(type(x)==int for x in vals)
    if cap and f==184320:assert vals[2]==0
    return np.array(vals,dtype=object)
 def rec(k,f,a,b):
    try:
        test(k,f,a,b,np.array([[w(k+i*a,f+j*b) for j in range(2)] for i in range(2)],dtype=object))
        return 1
    except AssertionError:
        if a%12 or b%12:raise
        return sum(rec(k+i*a//2,f+j*b//2,a//2,b//2) for i,j in product(range(2),repeat=2))
 if cap:
    print('cap',rec(627000,0,34560,184320),len(weights))
    if generate:json.dump(weights,open(name,'w'))
    sys.exit(0)
 print('far',cover(far,9695*S//10000,S))
 print('sharp',cover(lambda k:sharp(k,I(0,S//50)),9695*S//10000,S))
 print('zig',cover(zig,9695*S//10000,S))
 print('middle',rec(969500,20000,30720,110592),len(weights))
 if generate:json.dump(weights,open('near.json','w'))
