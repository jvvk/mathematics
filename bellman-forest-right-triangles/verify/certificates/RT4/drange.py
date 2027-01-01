from dcheck import *
from scipy.optimize import brentq
def critical(k,v,mode,crit):
 h=runD(k,v,mode,True)
 u,R,G,M,Q,s,c,p,d0,m,A,B,C=[h[j] for j in 'u R G M Q s c p d0 m A B C'.split()]
 if crit==0:return u
 if crit==1:return G[0]-R[0] if mode==0 else 1+dot(sub(M,Q),N(R))-1/c
 if crit==2:return v[0]*(1 if mode==2 else -1)
 if crit==3:return s*p-2*(c*G[0]-s*G[1]) if mode==2 else d0
 if crit==4:return R[0]-C[0] if mode==3 else m-u
 return B[0]-A[0]
if __name__=='__main__':
 for idx,(l,h) in enumerate([(.23321,.234),(.245,.25),(.298,.3),(.324,.325),(.342,.3425),(.343,.344)]):
    for i in [idx-1,idx]:
        if 0<=i<=4:print(i,idx,brentq(lambda k:critical(k,guessD(k,i),i,idx),l,h,xtol=1e-14))
