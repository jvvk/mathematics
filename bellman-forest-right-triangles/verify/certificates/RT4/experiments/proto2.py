from wprobe import *
def trial(k,m,d,b=.2):
 f=m-d/2;g=m+d/2;r=1/k;R=k+r
 a=m+4*((1+k*m)/hypot(1,m)-1)/R
 Y=-.32;B0=-2*Y*(a-m);l=a+d*Y;j=a-d*Y
 D=1+m*B0-d*d*Y/2
 P=4*a/R;h=P*(1-b)/2;p=P-h
 A=D-P;B=l+B0+d*Y-h*r-p*k
 W=(A*(k-g)+B*(1+k*g))/((1+k*f)*(k-g)+(k-f)*(1+k*g));U=(A-W*(1+k*f))/(1+k*g)
 Z=P+W*hypot(1,f)+U*hypot(1,g)
 M=hypot(1,a)*hypot(1,Y*d)
 def side(f,g,l,h,p,W,U):
    z=W-(l-a+B0)/R
    arr=[complex(f,1)*z*R,h*complex(1,r),p*complex(1,k),U*complex(1+k*g,g-k),W*complex(1-r*f,-r-f)]
    return z,max((abs(sum(arr[i:j]))/M,i,j) for i in range(5) for j in range(i+1,6) if (i,j)!=(0,5))
 return Z/M-W0(k,m),l,j,side(f,g,l,h,p,W,U),side(g,f,j,p,h,U,W)
W0=W
if __name__=='__main__':
 for k in [.695,.7,.72,.75,.8,.9,.97]:
    for d in [0,.01,.03,.06]:
        print(k,d,trial(k,float(best(k)),d,min(.95,(k-.68)*4+4*d)))
