"""Integer-only certificates. Run python3 prior.py."""
if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from math import isqrt
from bisect import bisect_right
Q=10**32
def up(a,b):return -(-a//b)
def primes(P):
    a=bytearray([1])*(P+1)
    for i in range(2,isqrt(P)+1):
        if a[i]:
            for j in range(i*i,P+1,i):a[j]=0
    return [i for i in range(3,P+1,2) if a[i]]
P=100000
ps=primes(P)
def medium():
    # q=1.01; lo,hi enclose Q*q^i
    lo=[Q]; hi=[Q]
    for i in range(10100):
        lo.append(lo[-1]*101//100)
        hi.append(up(hi[-1]*101,100))
    assert lo[70]>2*Q
    def idx(p):return bisect_right(hi,p*Q)-1
    def top(p):
        j=idx(p)+1
        assert lo[j]>=p*Q
        return j
    # all primes in log bins below P
    mass=[0]*top(P)
    for p in ps:mass[top(p)-1]+=up(2*Q,p)
    # Use DJ A.1 from q^edge onwards
    # Any contiguous run of bins has mass <= sum(2/j) + .002.
    edge=idx(P)
    assert lo[edge]>95000*Q and lo[10060]>Q*up(271829**100,100000**100)
    assert 5*hi[1320]<5000000*Q
    rec=[up(Q*Q,l) for l in lo]
    u=rec.copy(); d=rec.copy()
    v=w=Q
    def sieve(p):
        nonlocal v,w,u,d
        shift=top(p)
        wold=w
        v=v*(p-2)//p;w=up(w*(p-2),p)
        du=[wold]*shift+d[:-shift]
        dd=[Q+p*r for r in rec[:shift]]+u[:-shift]
        u=[a+up(2*b,p) for a,b in zip(u,du)]
        d=[min(w,a+up(2*b,p)) for a,b in zip(d,dd)]
    counts=[]
    def score(i,end,z,b,R):
        # i <= log_q X <= end; Y=q^b
        j0=idx(z)
        assert b>j0 and b<i and j0<edge
        count=(end+160)//j0
        W=R*b-2*end-108
        assert W>0 and 8*j0>=end+160
        maxone=0
        weighted=0
        for j in range(j0,min(b,edge)):
            maxone=max(maxone,up(max(0,W-2*(b-j))*(w+u[i-j-1])*Q,lo[j]))
            weighted+=up((b-j)*mass[j]*(w+u[i-j-1]),Q)
        # Pay once per increase of the coefficient, by partial summation.
        prev=0
        for j in range(edge,b):
            h=j+1
            maxone=max(maxone,up(max(0,W-2*(b-j))*(w+u[i-h])*Q,lo[j]))
            coef=(b-j)*(w+u[i-h])
            weighted+=up(2*coef,j)+up(max(0,coef-prev),500)
            prev=coef
        # Surcharge for repeated prime factors with p not dividing N.
        sq=W*(up(2*Q,P-1)+2*rec[i-b])
        for p in ps[bisect_right(ps,z-1):]:
            j=top(p)
            if 2*j>i:
                sq+=W*up(2*Q,p-1);break
            sq+=up(2*max(0,W-(b-j))*(w+u[i-2*j]),p*p)
        assert 2*b>end+160
        # A prime >=q^b can divide both summands only if it divides N.
        # There is at most one such prime.
        weighted+=sq+count*maxone+W*(rec[b]+rec[i])
        good=v-d[i]
        if good<=0:return 100*Q
        # log N > i/101 by log(1+1/100)>1/101
        counts.append(((W*good-weighted)*i*i*10**6//(W*Q*4*101**2),i))
        return up((2*end+108)*Q,b)+up(weighted*Q,b*good)
    j=0
    results=[]
    for i in range(1320,8840,20):
        # z first prime above q^c 
        c=max(140+i//10,(i+187)//8)
        while idx(ps[j])<c:
            sieve(ps[j]);j+=1
        z=ps[j]
        b=min(72*i//100, 8*i//10-300)
        R=5
        r=score(i,i+20,z,b,R)
        assert (len(results)<376)==(R==5)
        results.append((up(r*10000,Q),i,z,b))
        if i%500==0 or r>=R*Q: print(results[-1],flush=True)
    assert len(results)==376
    for R,group in [(5,results)]:
        print("R =",R, "blocks =",len(group),"max =",max(group))
        assert max(group)[0]<R*10000
    print("min count coefficient in millionths, i =",min(counts))
    assert len(counts)==376 and min(counts)[0]>=6250

if __name__=='__main__':medium()
