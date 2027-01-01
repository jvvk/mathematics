from sharp import *
from explore import lp
def far(k):
 f=conv(130)/1000;r=1/k;R=k+r
 # equal mass at 0 and mirror; 1/6 each on displaced
 P=R*R-2+(r-k)*f
 a=[(R*f,R),(P,P*r),(P,P*k),(1+k*f,f-k),(1-r*f,-r-f),(0,-P*R)]
 M=(2*P+2*rt(1+f*f))
 for i in range(6):
    x=y=0
    for j in range(i,6):
        x+=a[j][0];y+=a[j][1]
        if i==0 and j<5:continue
        assert (x*x+y*y)<M*M*(1+k*k/9),(i,j,k)
def aux(k,f,row):
 r=1/k;R=k+r
 p,w,z,u,T,h=row;W=w+z
 M=p+h+(u+W)*rt(1+f*f)
 l=[(w*R*f,w*R),(z*R*f,z*R),(h,h*r),(p,p*k),(u*(1+k*f),u*(f-k)),(W*(1-r*f),-W*(r+f)),(0,-T)]
 b=[(u*R*f,u*R),(p,p*r),(h,h*k),(W*(1+k*f),W*(f-k)),(u*(1-r*f),-u*(r+f)),(0,T-R*(p+h))]
 for side,arr in enumerate([l,b]):
    for i in range(len(arr)):
        X=Y=0
        for j in range(i,len(arr)):
            X+=arr[j][0];Y+=arr[j][1]
            if i==0 and j<len(arr)-1 or not side and i>1 and j==6:continue
            assert X*X+Y*Y<M*M*(1+k*k/9),(i,j,side,k,f)
def get(k,f):
 t=np.degrees(np.arctan(k));g=np.degrees(np.arctan(f))
 # restrict tests
 us=[0,180+g,180+g+.0001]
 z=lp(t,g,g+.0001,g,180,us,True,'weights')
 return [round(v*1e7) for v in [z[3],z[4]*np.cos(np.radians(g)),z[5]*np.cos(np.radians(g)),z[1]*np.cos(np.radians(g)),z[-1],z[0]]]
if __name__=='__main__':
 for i in [970,975,980,990,999]:
    k=conv(i)/1000
    try:far(k)
    except Exception as e:print('far',e)
    for j in range(20,121,5):
        f=conv(j)/1000
        w=get(i/1000,j/1000)
        try:aux(k,f,w)
        except Exception as e:print('aux',e)
