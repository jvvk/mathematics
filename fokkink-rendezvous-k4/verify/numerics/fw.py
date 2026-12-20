import numpy as np, sys, time
L,U,t,iters,out = float(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
G=np.load("G.npy"); reg=np.load("reg.npy"); ext=np.load("ext.npy"); isE=np.load("isE.npy")
n=G.shape[0]
c = np.where(isE[None,:], L*ext + t*(1-U), L*reg + t*(0-U))      # m x n
m=c.shape[0]; dg=np.diag(G).copy()
# check Codex planes (no variance bonus) for reference
try:
    import pathlib
    P=np.load("/Users/vamshi/Documents/ChatGPT/robert fokkink/rendezvous/coupling/planes.npz")[sys.argv[6]].astype(np.float64)/1e8
    GZ=P@G; q=(GZ*P).sum(1); phi=(2*GZ+c).min(1)-q
    print("codex planes, no bonus: min",phi.min(),flush=True)
except IndexError: pass
start=c.argmin(1)
W=np.zeros((m,n)); W[np.arange(m),start]=1   # rows are mu_i
GW=G[start].copy()                           # rows: (G mu_i)
q=dg[start].copy()                           # mu G mu
lin=c[np.arange(m),start].copy()             # c . mu
T=time.time()
for k in range(iters):
    grad=2*GW+c
    b=grad.argmin(1); gb=grad[np.arange(m),b]
    f=q+lin; lb=gb-q
    if k%200==0 or k==iters-1:
        print(k,"lower(min_i)",lb.min(),"upper(min_i f)",f.min(),"median gap",np.median(f-lb),round(time.time()-T),flush=True)
    # FW direction e_b - mu: line search
    gmu=GW[np.arange(m),b]
    dGd=dg[b]-2*gmu+q
    slope=gb-(2*q+lin)          # grad.(e_b-mu)
    gam=np.clip(-slope/(2*np.maximum(dGd,1e-18)),0,1)
    W*= (1-gam)[:,None]; W[np.arange(m),b]+=gam
    GW=(1-gam)[:,None]*GW+gam[:,None]*G[b]
    q=(1-gam)**2*q+2*gam*(1-gam)*gmu+gam**2*dg[b]
    lin=(1-gam)*lin+gam*c[np.arange(m),b]
np.save(out,W)
