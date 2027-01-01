# Independent float64 re-derivation of tables and selected blocks, written from proof.md sections 6-8.
import numpy as np, math, sys
def primes(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return [int(p) for p in np.nonzero(s)[0] if p>2]
ps=primes(200)[:25]
c=0.9125
w0=[];V=1.0
for p in ps:
    w0.append(c/math.sqrt(V)); V*=1-2/p
def law(B,L,Hp,n=24):
    N=4*B
    q=1 if Hp==0 else (B if n<24 else int(math.floor(B*w0[24]/Hp)))
    P=np.zeros(N+1); P[0]=(q/B)**2
    j=np.arange(q+1,B+1,dtype=float)
    a=2*j*np.log(j/(j-1)) if len(j) else j
    ar=a[::-1].copy()
    for k in range(q+1,N+1):
        m=min(k,B)-q            # number of j terms
        # sum_{j=q+1}^{q+m} a_j P[k-j]
        P[k]=np.dot(a[:m],P[k-q-1:k-q-1-m:-1] if k-q-1-m>=0 else P[k-q-1::-1])/k
    if Hp:
        for p in ps[:n]:
            s=math.ceil(B*math.log(p)/L-1e-12)
            Pn=(1-2/p)*P
            Pn[s:]+=2/p*P[:N+1-s]
            P=Pn
    kk=np.arange(N+1)/B
    return np.cumsum(P),np.cumsum(P*kk),np.cumsum(P*kk*kk)
def idx(B,s,L,Hp):
    return int(math.floor(B/2*(s-1.80/L))) if Hp else int(math.floor(B/2*(s-2.24/L)))-20
T=1000;NN=30*T
cap=np.zeros(NN+1)
def inc(B,L,Hp,n=24):
    C,_,_=law(B,L,Hp,n)
    for i in range(3200,6001):
        cap[i]=max(cap[i],1.00001/C[idx(B,i/T,L,Hp)]-1)
for n in range(2,24): inc(600,w0[n],w0[n],n)
L=w0[24]
while L<300:
    inc(1100,L,L*1.06); L*=1.06
inc(9000,300,0)
D=np.minimum(1,np.exp(8-np.arange(NN+1)/T)); A=np.zeros(NN+1)
ii=np.arange(NN+1,dtype=float)
for _ in range(30):
    tot=1e-6*T*T
    for i in range(NN,3199,-1):
        if i<NN: tot+=(2*i+1)*D[i-T]
        A[i]=1e-10+tot/i**2
        if i<=6000:A[i]=min(A[i],cap[i])
    tot=1e-6*T*T
    for i in range(NN,4199,-1):
        if i<NN: tot+=(2*i+1)*A[i-T]
        D[i]=min(D[i],1e-10+tot/i**2)
for i in (3200,4000,5000,5249,6000,6249,7249): print(i,A[i],D[i])
Af=lambda t:t*(0.58+0.08*t-0.12*t*t)
def score(B,L,Hp):
    C,M,U=law(B,L,Hp)
    v=7.25;v0=7.2498;y=5.175;m0=2*v+0.7/L
    benefit=(5-m0/y)*(1-D[7249])
    single=0
    for j in range(max(2,math.ceil(5.4*B/L)),B):
        t=j/B;t1=(j+1)/B;z=min(20,t*L);d=.997 if z>=10 else .97
        pm=max(199,min(1e8,math.floor(math.exp(z*d))))
        a=max(0,Af(t*(1-1/(pm-1)))-1/(pm-2))
        single+=2/(j+1)*a*a*(4-(m0-d*t)/y)*(1-D[int(math.floor(T*(v0-t1)+1e-9))])
    charge=0;cost={};mx=0
    j=B
    while .999*j/B<y:
        t=j/B;t1=(j+1)/B
        i=idx(B,v0-t1,L,Hp)
        if i not in cost:
            mu=M[i]/C[i];k=0
            r=np.arange(1,min(i,B)+1)
            num=C[i-r]+1e-6-(1-Af(r/B))*C[i]
            den=M[i-r]+(r/B-mu)*C[i-r]
            need=num>0
            assert np.all(den[need]>0)
            if need.any(): k=np.max(num[need]/den[need])
            assert 0<=k<=1 and k*(i/B-mu)<=1
            cost[i]=1.00001*(C[i]+k*k*(U[i]-mu*mu*C[i])+4e-6)/C[i]**2
        mx=max(mx,cost[i])
        charge+=2/j*(1-.999*t/y)*cost[i]
        j+=1
    loss=.37/L
    print(L,Hp,B,benefit,single,charge,loss,benefit+single-charge-loss,'maxcost',mx,flush=True)
for a in sys.argv[1:]:
    B,L,Hp=a.split(',');score(int(B),float(L),float(Hp))
