from grid import *
import itertools
def masks(n):
 for t in itertools.product((0,1),repeat=n-2):
    i=j=0
    seq=[0]
    for b in t:
        if b:i-=1;seq.append(i%n)
        else:j+=1;seq.append(j)
    yield seq+[(j+1)%n]
def coeff(n):
    m=np.zeros((n,n),complex)
    for i in range(n):
        for k,v in zip([-3,0,5],[1,R,2]):
            j=(i+k*(n//12))%n
            m[j,i]=pol(360*j/n)*v
    return m
def fast(m,q=24):
    a=(pol(np.arange(q)*360/q)[:,None,None]*m).real.reshape((-1,m.shape[1]))
    r=linprog(-np.ones(m.shape[1]),a,np.ones(len(a)))
    return -r.fun*R*np.cos(np.pi/q),r.x
if __name__=='__main__':
 n=12
 m=coeff(n)
 vals=[]
 for seq in masks(n):
    v,w=fast(m[seq].cumsum(0))
    vals.append((v,seq))
 print(np.histogram([v[0] for v in vals],bins=np.arange(1.4,2.4,.025)))
 for v,s in sorted(vals)[:20]:print(round(v,6),s)
