from halves import *
def dyn(x,y=None,g=30,add=(),labels=False):
 # angle relative to b=0. t=x>0. a=180.
 angles=sorted(set(round((a+v)%360,8)%360 for a in np.arange(0,360,g) for v in ([0,x] if x!=-1 else [0])+list(add)+([] if y==None else [-y])))
 n=len(angles)
 C=np.zeros((n,n+1),complex)
 for i,a in enumerate(angles):
    for off,w in zip([-90,0,150],[1,R,2]):
        j=angles.index(round((a+off)%360,8)%360)
        C[j,i]=pol(angles[j])*w
 h=angles.index(180)
 C[h,-1]=1
 M=[];info=[]
 for r,t in enumerate([x,y]):
    D=C.copy()
    if not r:
        D[h,:n]=0
        A=angles[:h+1]
    else:
        D[h,-1]=-1
        D=D[(-np.arange(n))%n]
        A=[0]+[round(360-a,8) for a in angles[h:][::-1]]
    P=D.cumsum(0)
    for j,b in enumerate(A):
        for k in range(1,j+1):
            if t!=None and t!=-1 and (b==180 and A[k-1]>=t or b!=180 and A[k]<t):continue
            M.append(P[j]-P[k-1]);info.append((r,A[k],b))
 if labels:return np.array(M),angles,info
 return np.array(M)
if __name__=='__main__':
 for x in [.01,1,2,3,4,5,7,10,14,15,16,20,25,28,29,30,40,50,60,70,80,90,100,120,150,179]:
    print(x,*[round(float(solve(dyn(x,g=g),q=48)),7) for g in (30,15)],flush=True)
