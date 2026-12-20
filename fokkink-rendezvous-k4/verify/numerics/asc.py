import numpy as np, sys, time
L,U,t,iters,eta,tau,key,out=float(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]),float(sys.argv[6]),sys.argv[7],sys.argv[8]
G=np.load("G.npy"); reg=np.load("reg.npy"); pair=np.load("pair.npy"); rows=np.load("rows.npy"); isE=np.load("isE.npy")
n=G.shape[0]; m=len(rows)
creg=L*reg - t*U            # inf on exceptional columns
cp=L*pair + t*(1-U)
src=key if key.endswith(".npy") else None
Z=np.load(src) if src else np.load("/Users/vamshi/Documents/ChatGPT/robert fokkink/rendezvous/coupling/planes.npz")[key].astype(np.float64)/1e8
def evaluate(Z):
    GZ=Z@G; q=(GZ*Z).sum(1)
    R=2*GZ-q[:,None]+creg
    GZb=GZ[:,rows]; ZGZ=GZ@Z.T
    Q=q[:,None]+q[None,:]
    P=GZb+GZb.T-Q/2+cp+(Q-2*ZGZ)/(2*U)
    np.fill_diagonal(P,np.diag(2*GZb)-q+np.diag(cp))
    return GZ,R,P
best=-1;T=time.time()
for k in range(iters):
    GZ,R,P=evaluate(Z)
    v=min(R.min(),np.triu(P).min()+0*P[0,0]); v=min(R.min(),P.min())
    if v>best: best=v; np.save(out,Z)
    if k%10==0: print(k,"gain",v,"reg",R.min(),"pair",P.min(),round(time.time()-T),flush=True)
    a=np.exp(-(R-v)/tau); a[~np.isfinite(a)]=0
    w=np.exp(-(np.triu(P)-v)/tau)*np.triu(np.ones((m,m)))
    tot=a.sum()+w.sum(); a/=tot; w/=tot
    Wp=w+w.T; dgw=np.diag(w).copy(); np.fill_diagonal(Wp,0)
    # v_i = 2a_i - 2A_i z_i + sum_k Wp_ik(e_{b_k} - (1-1/U) z_i - z_k/U) + diag: 2 dgw_i (e_{b_i} - z_i)
    V=2*a-2*a.sum(1)[:,None]*Z
    E=np.zeros((m,n)); np.add.at(E.T, rows, Wp.T)   # E[i,b]=sum_k Wp_ik [b_k=b]
    V+=E-(1-1/U)*Wp.sum(1)[:,None]*Z-(Wp@Z)/U
    V[np.arange(m),rows]+=2*dgw; V-=2*dgw[:,None]*Z
    Z=Z+eta*V/np.abs(V).sum(1).max()*1e-0
print("best",best)
