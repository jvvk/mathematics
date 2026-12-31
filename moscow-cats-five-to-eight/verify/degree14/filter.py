from flint import fmpz_poly as Poly,arb,acb,ctx
import sys
ctx.prec=96
def allpolys(d):
 for i,line in enumerate(sys.stdin if __import__('os').getenv('STREAM') else open('list'+str(d))):
    if i%int(__import__('os').getenv('SPLIT',1))!=int(__import__('os').getenv('ID',0)):continue
    yield list(map(int,line.split()))
def reject(q,z):
 for l in [z,[1/x for x in z]]:
    for x in l:
        if abs(x)<arb(399)/500:return 1
        if l is z and abs(x)<q and abs(1-x)>0 and (1+(abs(x)**17))/(9*abs(1-x))+abs(x)/q*(1/(9*(1-q))-1)<1:return 2
 return 0
if __name__=='__main__':
 
 for arg in sys.argv[1:]:
    d=int(arg)
    c=[0]*6
    # polynomial in y = 1/(1-x)-9
    basis=[(Poly([8,1])**i*Poly([9,1])**(d-i)) for i in range(d+1)]
    for p in allpolys(d):
        c[0]+=1
        b=sum((v*a for v,a in zip(basis,p) if a))
        if min(b)>=0 or max(b)<=0:continue
        c[1]+=1
        a=Poly(p)
        factors=a.factor()[1]
        if len(factors)!=1 or factors[0][1]!=1:continue
        z=[r for r,j in a.complex_roots()]
        for r in z:
            if not r.imag.contains(0) or r.real<arb(8)/9 or r.real>1:continue
            assert r.imag==0 and r.real>arb(8)/9 and r.real<1
            q=r.real
            c[2]+=1
            f=reject(q,z)
            c[f+3]+=1
            if f==0:print(float(q),p,flush=True)
    print(d,c,file=sys.stderr,flush=True)
