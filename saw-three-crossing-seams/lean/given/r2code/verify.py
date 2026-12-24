"""Integer checker. Each pair of Python lists is an interval in units of 2^-56."""
from pathlib import Path
from fractions import Fraction
import hashlib,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
if not __debug__:raise RuntimeError("assertions required")
folder,trial,cache=map(Path,sys.argv[1:4])
cache.mkdir(exist_ok=True)
target,q,G=map(int,(folder/'params').read_text().split())
M,D,n=map(int,sys.argv[4:])
assert 1<=n<=M<=17 and M-n<=D<=min(M,10) and 1<=G<=100
assert q==(10**6<<64)//target and q*target < (10**6<<64)
S=1<<56
def constant(x):return [x],[x]
def summed(seq):
    v=list(seq)
    return tuple([sum(col) for col in zip(*(a[t] for a in v))] for t in range(2))
def subtract(a,b):
    assert len(a[0])==len(b[0])
    return check(([max(x-y,0) for x,y in zip(a[0],b[1])],[x-y for x,y in zip(a[1],b[0])]))
def check(a):
    assert len(a[0])==len(a[1]) and all(0<=x<=y<2**64 for x,y in zip(*a))
    return a
def mult(a,v):
    assert len(a[0])==1
    return tuple([(a[t][0]*x+t*(S-1))//S for x in v[t]] for t in range(2))
def pairing(a,b):
    assert len(a[0])==len(b[0])==G*G
    return tuple([(2*sum(a[t][i*G+j]*b[t][j*G+i] for i in range(G) for j in range(G))+t*(S-1))//S] for t in range(2))
B=[constant(S)];I=[None];C=[None];F=[None]
for w in range(1,M+1):
    values=[]
    for t in range(2):
        rows=(folder/f't{w}-{t+1}').read_text().splitlines()
        assert len(rows)==G*G+1
        v=[]
        for k,line in enumerate(rows):
            a,i,j,b,x=map(int,line.split())
            assert (a,b)==(w,t) and (i,j)==(((k-1)//G+1,(k-1)%G+1) if k else (0,0))
            v.append((x+t)//2)
        values.append(v)
    check(values)
    B.append(tuple([v[0]] for v in values))
    C.append(tuple(v[1:] for v in values))
    r=B[w];u=C[w]
    for i in range(1,w):
        r=subtract(r,mult(I[i],B[w-i]))
        u=subtract(u,mult(I[i],C[w-i]))
    I.append(r);F.append(u)
    print('width',w,'B',*map(sum,B[w]),'I',*map(sum,r))
# Recompute each transport on demand. Only resume completed exact inputs.
total=(M-n)*(M-n+1)+D*(D+1)
done=0
workers=ThreadPoolExecutor(2)
def operator(d,v):
    global done
    result=[]
    def side(t):
        inp=' '.join(map(str,[t]+v[t]))+'\n'
        args=['./kernel',str(d),str(G),str(q)]
        key=hashlib.sha256((' '.join(args)+'\n'+inp).encode()).hexdigest()
        path=cache/key
        if not path.exists():
            text=subprocess.check_output(args,input=inp,text=True)
            temp=cache/(key+'.tmp')
            temp.write_text(text);temp.rename(path)
        z=list(map(int,path.read_text().split()))
        assert len(z)==G*G
        return key,z
    for t,(key,z) in enumerate(workers.map(side,[0,1])):
        result.append(z)
        done+=1
        with open(cache/'progress.log','a') as f:
            print(f'{done}/{total} d={d} side={t} {key}',file=f)
    return check(result)
def transport(d,v):
    z=operator(d,v)
    for k in range(1,d):
        z=subtract(z,mult(pairing(v,F[k]),C[d-k]))
    return z
score=summed(I[1:])
print('base',*map(sum,score))
V={}
for i in range(n,M+1):
    vi=F[i]
    for j in range(n,i):
        vi=subtract(vi,transport(i-j,V[j]))
    V[i]=vi
    gain=pairing(vi,summed(F[M-i+1:]))
    score=summed([score,gain])
    print('start',i,'gain',*map(sum,gain),'total',*map(sum,score),flush=True)
source=summed(V.values())
assert min(source[0])>0
u=list(map(int,trial.read_text().split()))
assert len(u)==G*G and min(u)>0 and max(u)<2**64
W=(u,u)
K={}
bonus=constant(0)
for d in range(1,D+1):
    z=transport(d,W)
    for j in range(1,d):
        z=subtract(z,transport(d-j,K[j]))
    K[d]=z
    gain=pairing(z,summed(F[M-d+1:]))
    bonus=summed([bonus,gain])
    print('distance',d,'gain',*map(sum,gain),flush=True)
assert done==total
lower=summed(K.values())[0]
# Choose rational scaling with strict slack in the subsolution.
factor=min((s*S-1)//(x-y) for x,y,s in zip(u,lower,source[0]) if x>y)
assert factor>0 and all(factor*(x-y)<S*s for x,y,s in zip(u,lower,source[0]))
value=score[0][0]*S+factor*bonus[0][0]
print('parameters',M,D,n,G,q)
print('scale',S,'factor',factor)
print('numerator',value,'denominator',S*S)
print('surplus',value-S*S)
print('ratio for display',value/(S*S))
assert value>S*S
print('PASS',Fraction(1<<64,q),'>',Fraction(target,10**6))
