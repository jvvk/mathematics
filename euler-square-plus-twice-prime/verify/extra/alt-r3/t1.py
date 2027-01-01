import numpy as np, math
from math import gcd
def bump(x,a,b,c,d):
    # smooth: 0 outside (a,d), 1 on [b,c]
    def s(t):
        t=np.clip(t,1e-12,1-1e-12); f=np.exp(-1/t); g=np.exp(-1/(1-t)); return f/(f+g)
    return s((x-a)/(b-a))*s((d-x)/(d-c))
v=lambda x: bump(x,.5,.75,2,3)
bq=lambda x: np.where(x<=.5,1.0,np.where(x>=1,0.0,(lambda t: (np.exp(-1/np.clip(1-t,1e-12,1))/(np.exp(-1/np.clip(1-t,1e-12,1))+np.exp(-1/np.clip(t,1e-12,1)))))((x-.5)/.5)))
rng=np.random.default_rng(0)
for X,P in [(10**5,20),(10**5,60),(4*10**5,40),(4*10**5,150)]:
    Y=math.sqrt(X)
    k=np.arange(0,int(math.sqrt(1.6*X))+5); Fk=2*k*(k+1); amp=(4*k+2)*v(Fk/X)
    tq=np.linspace(.5,3,6001); vt=v(tq); dt=tq[1]-tq[0]
    def W(eta): # vectorised
        eta=np.atleast_1d(eta)
        return X*(vt[None,:]*np.exp(2j*np.pi*X*eta[:,None]*tq[None,:])).sum(1)*dt
    fr=[]
    for q in range(1,P+1):
        b=float(bq(np.array(q/P)))
        if b==0: continue
        kk=np.arange(q); 
        for a in range(q):
            if gcd(a,q)==1:
                g=np.exp(2j*np.pi*a*(2*kk*(kk+1)%q)/q).mean()
                fr.append((a/q,b*g))
    pts=np.array([f for f,_ in fr]); cf=np.array([c for _,c in fr])
    alphas=list(rng.random(150))+[a/q+e for q in range(1,P+1,max(1,P//12)) for a in (1,) if gcd(a,q)==1 for e in (0,.3/X,1/X,3/X,.5/(q*Y))]+[a/q for q in (P+1,2*P+1,int(Y)) for a in (1,)]
    worst=0
    for al in alphas:
        T=(amp*np.exp(2j*np.pi*al*Fk)).sum()
        d=al-pts; d=d-np.round(d)
        m=np.abs(d)*X<400
        Ts=(cf[m]*W(d[m])).sum() if m.any() else 0
        worst=max(worst,abs(T-Ts))
    print('X',X,'P',P,'max|T-T*|',worst,' X/sqrt(P)',X/math.sqrt(P),'ratio',worst/(X/math.sqrt(P)))
