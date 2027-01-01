import numpy as np, math
from math import gcd, log, sqrt, pi
from functools import lru_cache
@lru_cache(None)
def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,math.isqrt(p)+1))]
@lru_cache(None)
def mu(n):
    return 0 if any(n%(p*p)==0 for p in factors(n)) else (-1)**len(factors(n))
def units(q):return np.array([a for a in range(q) if gcd(a,q)==1])
def sym(n,p):return (pow(int(n),(p-1)//2,p)+1)%p-1
def coeff(q,m):
    if not mu(q):return 0
    return mu(q)*math.prod((-1)**int(m) if p==2 else sym(2*m+1,p)/(p-1) for p in factors(q))
def e(t):return np.exp(2j*pi*t)
def f(k):return 2*k*(k+1)
def H(a,q,h=0):
    b=np.arange(q)
    return sum(e(((a*f(b)+h*b)%q)/q))
def lam(B):
    L=np.zeros(B)
    for p in range(2,B):
        if L[p]==0:
            L[p::p]=-1
            j=p
            while j<B:
                L[j]=log(p)
                j*=p
    return np.maximum(0,L)
# Recorded normalised terms of (g:10)-(g:14) and the singular-series comparison (experiment.out).
RECORDED={1024:((12.047058823529412,85,0.946915721298531),(0.0240721,0.0027033,0.0001528,9.4e-06,0.0472331,0.0802728),
                (0.30135433079738544,0.4286376953125,0.3414454984657438)),
          4096:((22.14054054054054,185,1.242262529022606),(0.0248817,0.0023882,9.03e-05,1.05e-05,0.0376671,0.0790523),
                (0.2641271614720503,0.24936438666449653,0.2668050832922059)),
          16384:((41.06265664160401,399,1.4659645055970592),(0.0250927,0.0024914,5.32e-05,9.5e-06,0.0315306,0.0729624),
                 (0.2464976344032097,0.11899891697827182,0.18954124506161268))}
def close(xs,ys,tol=1e-6):
    return len(xs)==len(ys) and all(abs(x-y)<=tol*max(1,abs(y)) for x,y in zip(xs,ys))
def check():
    err=0; ratio=0; count=0
    for q in range(1,49):
        a=units(q)
        G=np.array([H(i,q) for i in a])
        for m in range(q):
            err=max(err,abs(mu(q)*sum(G*e(-a*m/q))/(q*len(a))-coeff(q,m)))
            count+=1
        for i in a:
            for h in range(q):
                ratio=max(ratio,abs(H(i,q,h))/sqrt(q))
    assert count==1176 and err<1.31e-15 and ratio<=2+1e-9,(count,err,ratio)
    print('coefficient count, max error, max |H|/sqrt(q)',count,err,ratio)
    for M in [1024,4096,16384]:
        J=64*M
        n=np.arange(J)
        g=lam(J)*np.exp(-n/M)
        S=np.fft.ifft(g)*J
        l=log(2*M)
        print('M',M,'xi multiples of 1/M: 1/64,1/4,1,8,M/2')
        def ratios(W):
            return [round(float(W[0]+sum(W[1:b])+sum(W[1-b:])*(b>1)+(W[b]+W[-b])/2)/(M*b*l*l),7) for b in (1,16,64,512,J//2)]
        z=1/M-2j*pi*np.fft.fftfreq(J)
        for chi in [[1],[0,1,-1],[0,1,0,-1],[0,1,1j,-1j,-1],[0,1,0,0,0,1],[0,1,0,0,0,-1,0,1,0,0,0,-1]]:
            C=np.fft.ifft(g*np.take(chi,n%len(chi)))*J
            rr=ratios(abs(C-int(-1 not in chi)/z)**2)
            assert M<16384 or max(rr)<0.08,(M,len(chi),rr)
            print('character',len(chi),rr)
        for q in [1,2,4,8,16,M]:
            # Full grid integration for small moduli, via averaging over odd shifts for q=M
            if q==M:
                W=np.tile(np.roll(abs(S)**2,J//q).reshape(q//2,-1).mean(axis=0)/2,q//2)
            else:
                A=units(q)
                W=sum(abs(np.roll(S,-a*(J//q))-mu(q)/len(A)/z)**2 for a in A)/q
            rr=ratios(W)
            assert M<16384 or max(rr)<0.08,(M,q,rr)
            print('additive',q,rr)
        Q=math.ceil(sqrt(M*log(M))); P=M/Q
        k=np.arange(math.isqrt(J//2)+1); r=f(k); r=r[r<J]
        w=np.zeros(J); w[r]=np.exp(-r/M); W=np.fft.ifft(w)*J
        T=np.zeros_like(S); U=T.copy(); major=np.zeros(J,bool)
        m=np.arange(M//2+1,M+1)
        B=np.zeros(len(m)); C=B.copy()
        D=P
        while D>=1:
            for q in range(int(D/2)+1,int(D)+1):
                A=units(q)
                for a in A:
                    t=a/q
                    i=np.arange(math.ceil(J*(t-2/(D*Q))),math.floor(J*(t+2/(D*Q)))+1)
                    v=1/M-2j*pi*(i/J-t)
                    i=i%J
                    assert not major[i].any()
                    major[i]=1
                    T[i]=mu(q)/len(A)/v
                    U[i]=sqrt(pi/8)*H(a,q)/q/np.sqrt(v)
            D/=2
        for q in range(1,int(P)+1):
            b=np.array([coeff(q,x) for x in m])
            B+=b; C+=b*(1-q/P)
        R=np.fft.fft(S*W)[m].real/J*np.exp(m/M)
        V=np.fft.fft(T*U)[m]/J*np.exp(m/M)
        scale=(M*log(M))**1.5
        pq=(P,Q,max(abs(W[~major]))**2/Q)
        terms=[round(x/scale,7) for x in (
            sum(abs((S*W)[~major])**2)/J,sum(abs(((S-T)*W)[major])**2)/J,
            sum(abs(T*(W-U))**2)/J,sum(abs(V-B*np.sqrt(m/2))**2),
            sum((B-C)**2*m/2),sum((R-C*np.sqrt(m/2))**2))]
        assert close(pq,RECORDED[M][0]) and close(terms,RECORDED[M][1],1e-5),(M,pq,terms)
        print('P Q, minor max W^2/Q',*pq)
        print('minor,I1,I2,extension,taper,final / scale',*terms)
        primes=np.flatnonzero(lam(4000)>0)
        primes=[int(p) for p in primes if p>2 and all(p%d for d in range(2,math.isqrt(p)+1))]
        select=m%4==1
        prod=np.array([math.prod(1-sym(2*x+1,p)/(p-1) for p in primes) for x in m[select]])
        summary=(min(prod),min(C[select]/2),np.mean((prod-C[select]/2)**2)**.5)
        assert close(summary,RECORDED[M][2]),(M,summary)
        print('min product(<4000), min tapered/2, rms difference',*summary)
if __name__=='__main__':check()
