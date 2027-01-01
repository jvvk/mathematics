from check import *
def sharp(k,f):
 r=1/k;R=k+r;a=k/3
 p0=4*k/(3*R);w0=p0/2
 T1=conv(11)/10
 w1=-conv(11)/20
 p1=-1
 p=p0+p1*f;w=w0+w1*f;W=1-p;z=W-w
 T=2*a+T1*f
 assert p>0 and w>0 and 1-r*f>0 # z>=0 algebraically
 l=[(R*f*w,R*w),(R*f*z,R*z),(p,k*p),(W*(1-r*f),-W*(r+f)),(0,-T)]
 b=[(p,r*p),(W*(1+k*f),W*(f-k)),(0,T-R*p)]
 def less(x,y,X,Y):
    assert 2*(x*X+y*Y)+f*(X*X+Y*Y)<0,('critical',x,y,X,Y,k,f)
 # full horizontal 1+kWf, vertical on right -a+(T1+W)f
 less(1,-a,k*W,T1+W)
 less(1,a,k*W-R*w,-W-R*w1)
 less(1,-a,k*W-R*w,-W-R*w1-T1)
 less(1,a,k*W,R*p1+W)
 less(1-p0,-a-r*p0,k*W-p1,T1+W-r*p1)
 assert k-R*W-f*W>0 and 1-r*f*W>0
 for side,arr in enumerate([l,b]):
    for i in range(len(arr)):
        X=Y=0
        for j in range(i,len(arr)):
            X+=arr[j][0];Y+=arr[j][1]
            if side==0 and ((i==0 and j<4) or (i>1 and j==4) or (i,j) in [(0,4),(1,4),(1,3),(2,3)]):continue
            if side==1 and ((i,j) in [(0,2),(0,1),(1,2)]):continue
            assert X*X+Y*Y<1+a*a,(side,i,j,k,f)
if __name__=='__main__':
 for j in [100,97,95,94,93,92,91,90,89,88,87,86,85,84]:
    for n in range(1,11):
        try:sharp(conv(j)/100,conv(n)/100)
        except Exception as e:print(j,n,e);break
