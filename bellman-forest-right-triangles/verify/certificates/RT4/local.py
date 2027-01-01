# SUPERSEDED ON THE STRIP (note added 31 Dec 2026 / 1 Jan 2027, independent check): mixed() below tests the printed
# entry X = R z for the left 1:3 sum, but p = 1/2 + f - h contributes its own f, so S_x = 1/2 + f(1 + R z); it also
# skips that suffix in the direct norm check ((0,1,3) in the skip list). With the correct entry this measure proves
# less than P for every f > 0 on k in [.661, .714], f in [0, .012], so this file does NOT prove that strip. The proof
# of the strip is the repaired measure in verify/independent/rt4_high_smallf.py (strip C2, 59,199 boxes). See the
# erratum in high.md, "Small f in case C". The code is kept unchanged as the record of the first certificate.
import sys as _sys
print("local.py: superseded on the strip k in [.661,.714], f in [0,.012]; see verify/independent/rt4_high_smallf.py", file=_sys.stderr)
from bounds import *
I.__pow__=lambda x,n:x*x if n==2 else 1/0
def mixed(k,f):
 r=1/k;R=k+r;a,b,_=par(k);H=conv(1)/2;M=1+a*a
 h=Q(139)-Q(980)*(k-Q(661));p=H+f-h;W=H-f
 mu=-Q(480);tau=Q(850)
 w0=(k*H+h*(r-k)+a/2)/R;w=w0+f*mu
 z=W-w;T=(a+k)/2+tau*f
 assert z>0 and w>0 and h>0 and p>0
 def less(x,y,X,Y):
    assert 2*(x*X+y*Y)+f*(X*X+Y*Y)<0,(x,y,X,Y)
 less(H,b,R*z,-r-R*mu)
 less(1,-a,k*W-R*w,-R*mu-W-tau)
 less(H,-b,k*W-1,W-r+tau)
 L=[(R*f*w,R*w),(R*f*z,R*z),(h,h*r),(p,p*k),(W*(1-r*f),-W*(r+f)),(0,-T)]
 B=[(p,p*r),(h,h*k),(W*(1+k*f),W*(f-k)),(0,T-R*(p+h))]
 for side,A in enumerate([L,B]):
    for i in range(len(A)):
        X=Y=0
        for j in range(i,len(A)):
            X+=A[j][0];Y+=A[j][1]
            if i==0 and j<len(A)-1 or not side and i>1 and j==5:continue
            if (side,i,j) in [(0,1,3),(0,1,5),(1,2,3)]:continue
            if (side,i,j)==(1,1,3):X=H+h+f*(k*W-1);Y=h*k-b+f*(W-r+tau)
            assert X*X+Y*Y<M,(side,i,j,X,Y,M,k,f)
if __name__=='__main__':
 for i in range(12):
    print(i,cover(lambda k:mixed(k,I(i*S//1000,(i+1)*S//1000)),661*S//1000,714*S//1000))
def inner(k,m,d,B):
 f=m-d/2;g=m+d/2;r=1/k;R=k+r
 a=m+4*m*(2*k+(k*k-1)*m)/(R*rt(1+m*m)*(1+k*m+rt(1+m*m)))
 Z=a/(2*m);M=1+a*a;P=4*a/R;H=P*(1-B)/2
 D=1+m*a-d*d*Z/2
 A=D-P;C=d*Z+B*P*(r-k)/2
 diff=(C*(1+k*m)-d*A/2)/((k-m)*(1+k*m)+k*d*d/4)
 total=(A+k*d*diff/2)/(1+k*m)
 assert B*P*(r-k)>d*(total+2*Z*m*m)
 assert D*D+d*d*Z*Z<M
 for x,y,W,U,w,h,p in [(f,g,(total+diff)/2,(total-diff)/2,a+d*Z,H,P-H),(g,f,(total-diff)/2,(total+diff)/2,a-d*Z,P-H,H)]:
    z=R*W-w
    assert z>0 and w>0 and h>0 and p>0
    # subtract last, first
    assert W*(1+r*r)*(1+x*x)<2*(1-r*x-a*(r+x))
    assert z*(1+x*x)<2*(x+a)
    # remaining intervals: remove both, or omit B,C, or omit z,h
    assert (1-z*x-W*(1-r*x))**2+(a-z+W*(r+x))**2<M
    assert (z*x+P)**2+(z+h*r+p*k)**2<M
    assert (1-z*x-h)**2+(a-z-h*r)**2<M
    assert (W*(r+x)+U*(k-y))**2+(W*(1-r*x)+U*(1+k*y))**2<M
    assert (p+U*(1+k*y))**2+(p*k+U*(k-y))**2<M
def rec(k,m,d,B):
 try:inner(k,m,d,B);return 1
 except AssertionError:
    widths=[k.h-k.l,6*(m.h-m.l),d.h-d.l]
    if max(widths)<10**9:print(k,m,d,B);raise
    i=widths.index(max(widths));sets=[k,m,d];x=sets[i];t=(x.l+x.h)//2
    sets[i]=I(x.l,t);a=rec(*sets,B)
    sets[i]=I(t,x.h);return a+rec(*sets,B)
if __name__=='__main__':
 for l,h,m,b in [(710,730,128,70),(730,770,128,115),(770,880,124,160),(880,950,118,275),(950,970,117,475)]:
    print(l,rec(I(Q(l).l,Q(h).h),I(Q(100).l,Q(m).h),I(0,Q(32).h),Q(b)),flush=True)
