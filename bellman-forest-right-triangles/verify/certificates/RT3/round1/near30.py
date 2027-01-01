"""Second interval. Uses the same integer intervals as verify.py."""
from verify import I, S, conv, root, sq
def data(k,z):
    r=1/k;c=1/root(1+k*k);y=1-c
    m=1-r*z-2*y
    v=root(y*y+z*z);w=root(m*m+z*z)
    sb=z/v;cb=y/v;sa=z/w;ca=m/w
    return 2*sb+sa-r*ca,y,m,v,w,sa,ca,sb,cb
def bracket(k):
    a=.12;b=.15
    for i in range(41):
        z=(a+b)/2
        if data((k.l+k.h)/(2*S),z)[0]>0:b=z
        else:a=z
    pad=10
    while True:
        l=I(int(a*S)-pad);u=I(int(b*S)+pad)
        assert l>0
        if data(k,l)[0]<0 and data(k,u)[0]>0: return I(l.l,u.l)
        pad*=2
def sharp(k):
    r=1/k;R=k+r;c=1/root(1+k*k);s=c*k
    z=bracket(k)
    _,y,m,v,w,sa,ca,sb,cb=data(k,z)
    assert m>0 and 0<sa<sb and k*y<z<r*y
    # implicit derivatives
    dy=k*c*c*c
    az=(m+r*z)/(w*w);bz=y/(v*v)
    ak=z*(2*dy-z*r*r)/(w*w);bk=-z*dy/(v*v)
    dz=-(2*cb*bk+(ca+r*sa)*ak+r*r*ca)/(2*cb*bz+(ca+r*sa)*az)
    assert ak+az*dz<0 and bk+bz*dz<0
    # escape, all breakpoints other than 0,t
    X=m+2*y
    assert X>s and (X-y)*R*sb+v>1
    assert (X-y)*R*(s*cb+c*sb)>1 and (X-y)*cb+v>s
    H=ca-cb;A=c*H;P=cb-H;p=(sb+k*P)/R;q=P-p
    T=A/s+R*q
    assert p>q>0 and H>0 and sb-r*H>-sa
    W=P+2*A
    assert 0<W<1
    Z=r*y
    assert Z*(r*r+9)>r and sq(1-r*Z)+9*Z*Z>W*W and sa<s
    left=[(p,r*p),(H,0),(q,-k*q),(H,-r*H),(0,-T)]
    right=[(H,r*H),(p,k*p),(H,0),(q,-r*q),(0,-R*(p-q))]
    for side,arr in enumerate([left,right]):
        for i in range(5):
            x=y=0
            for j in range(i,5):
                x+=arr[j][0];y+=arr[j][1]
                if not side and j==4 and i>0:continue
                if side and i==0 and j<4:continue
                if not side and i==0 and j>=2:continue
                if side and j==4 and i<=1:continue
                assert x*x+y*y<1,(k,side,i,j,x*x+y*y)
    return W
# Left class 1 includes all cases with t early. Right classes:
# 0: t/2 early; 1: t early but t/2 late; 2: t late.
# Columns p,q,A,B,U,V,J,T in units 1e-6. Interpolate from .564 to .578.
rows=[
 (1,0,(384136,185295,94545,0,0,244820,0,625500),(382233,194031,83555,0,0,249917,0,614812)),
 (1,1,(292335,0,125274,225660,63742,193579,0,380982),(309159,0,140121,205676,73897,171522,0,368471)),
 (2,0,(504637,174543,0,0,0,216517,0,748264),(516561,173626,0,0,0,209953,0,749873)),
 (2,1,(423462,0,0,236109,0,273006,0,739096),(470135,0,0,213177,0,253699,0,772556)),
 (2,2,(582737,0,0,257513,0,0,54845,955298),(602489,0,0,253340,0,0,47494,956231))]
def others(k,L):
    r=1/k;R=r+k;c=1/root(1+k*k);s=c*k
    C=root((1+c)/2);S1=s/(2*C)
    u=(1000*k-564)/14
    for ix,(pl,mi,row1,row2) in enumerate(rows):
        p,q,A,B,U,V,J,T=[(a+(b-a)*u)/1000000 for a,b in zip(row1,row2)]
        W=p+q+A+B+U+V+J
        # first two slots in both arrays are t/2,t
        left=[(U*S1/s,U*C/s),(p,p*r),(J/s,J/c),(B/c,0),
              (V*C/c,-V*S1/c),(q,-q*k),(A/c,-A/s),
              (R*U*S1,-R*U*C),(0,-T)]
        right=[(R*V*S1,R*V*C),(B/c,B/s),
               (p,p*k),(U*C/c,U*S1/c),(A/c+J/s,0),
               (q,-q*r),(V*S1/s,-V*C/s),(0,T-R*p-B/s-J/c)]
        for side,arr in enumerate([left,right]):
            cut=mi if side else pl
            for i in range(len(arr)):
                x=y=0
                for j in range(i,len(arr)):
                    x+=arr[j][0];y+=arr[j][1]
                    if j<len(arr)-1 and i<(0 if not side and pl==1 else cut):continue
                    if j==len(arr)-1 and cut<2 and i>cut:continue
                    assert (x*x+y*y)*L*L<W*W,(k,ix,side,i,j,root(x*x+y*y)*L/W)
if __name__=='__main__':
    assert __debug__
    assert sq(conv(57736)/100000)*3>1
    for j in range(56400,57736):
        k=I(j*S//100000,(j+1)*S//100000)
        L=sharp(k)
        others(k,L)
    print('PASS 1336 boxes on [0.564,0.57736]')
