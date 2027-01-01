from check import *
def orders(k,goal,rows):
 c=1/rt(1+k*k);s=k*c;q=c*s
 for i,(p,w,A,B,T) in enumerate(rows):
    assert min(p,w,A,B)>=0
    W=p+w+A+B
    left=[(q*p,c*c*p),(s*B,0),(q*w,-s*s*w),(s*A,-c*A),(0,-T)]
    right=[(s*B,c*B),(q*p,s*s*p),(s*A,0),(q*w,-c*c*w),(0,T-p-c*B)]
    for side,arr in enumerate([left,right]):
        late=i+side==2
        for a in range(5):
            X=Y=0
            for b in range(a,5):
                X+=arr[b][0];Y+=arr[b][1]
                if (late and a==0 and b<4) or (not late and a>0 and b==4):continue
                assert goal*goal*(X*X+Y*Y)<W*W,(k,i,side,a,b)
def getrows(k):
 from explore import lp
 t=np.degrees(np.arctan(k))
 q=k/(1+k*k)
 return [[round(v*10000) for v in np.r_[z[:-1]/q,z[-1]]] for z in [lp(t,l,h,L,H,[0,180,t,t+180],False,'weights') for l,h,L,H in [(0,t,0,t),(0,t,t,180),(t,180,0,t)]]]
if __name__=='__main__':
 for j in range(0,280,40):
    rows=getrows((j+20)/1000)
    print(j,rows,cover(lambda k:orders(k,conv(23)/10,rows),j*S//1000,(j+40)*S//1000))
