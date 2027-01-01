"""Illustration only. Compute sample paths using midpoints of verified enclosures."""
from math import sin,cos,pi,asin,tan,sqrt
from values import convert,tangent
from round1.verify import S,bracket
import verify2,capverify,slverify,asym
def mid(x):return (x.l+x.h)/(2*S)
def arc(center,r,a,b):
    return [center+r*(sin(u)+1j*cos(u)) for u in (a+(b-a)*i/64 for i in range(65))]
def path(t,both):
    K=convert(tangent(t));k=mid(K);c=1/sqrt(1+k*k);s=k*c;r=1/k;R=r+k
    if both:
        if t==26:
            d,h,ca,sa,cb,sb=[mid(v.x) for v in slverify.form(slverify.Jet(K,1))]
            C=c*c-s*s;F=2*c*s;x=(1-R*h-d*(C-k*F))/2
            w=c-r*h-2*x;X=x+d*C;H=h-d*F;D=X+x+w
        else:
            hh=capverify.solve(K);h=mid(hh)
            _,x,w,D,m,n,ca,sa,cb,sb,p,A=[mid(v) for v in capverify.fun(K,hh)]
            X=x;H=h
        a=asin(sa);b=asin(sb)
        e=x+w
        u=arc(e-D-k*H+1j*(H-k*D),s,a,b)
        z=[x+1j*h,X+1j*H]+u+[e]
        return [-v.conjugate() for v in z[::-1]]+z,[u,[-v.conjugate() for v in u]]
    if t==28:
        G,l,A,B,p,h,D,m,n,y=map(mid,asym.enclose(K))
        x=h*G/sqrt(1-G*G)
        u=arc(x-k*h+1j*(h-k*D),s,asin(sqrt(1-A*A)),asin(sqrt(1-B*B)))
        return [0,x+1j*h,x+y*sqrt(1-l*l)+1j*(h-y*l)]+u+[x+D],[u]
    if t==30:
        y=1-c;z=y;X=1-r*z
    elif t==40:
        y=3/(9+r*r);z=r*y/3;X=3*y
    else:
        hh=verify2.solve(K) if t<35 else bracket(K)
        _,sa,ca,sb,cb,sd,cd,z,X,y,f,j=map(mid,verify2.param(K,hh))
        a=asin(sa);d=asin(sd);e=X-1j*z
        u=arc((k+1j*(X-k*z))/R,-1/R,d,a)
        v=[0,f*(cb-1j*sb)]+u+[y-1j*z]
        return v+[e-w for w in v[::-1]],[u,[e-w for w in u]]
    return [0,y-1j*z,X-y,X-1j*z],[]
with open("paths.svg","w") as out:
 def emit(s):print(s,file=out)
 emit('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1040 840" font-family="Helvetica,Arial,sans-serif"><rect width="1040" height="840" fill="#f7f8fa"/>')
 emit('<text x="36" y="50" font-size="29" font-weight="bold" fill="#152f42">Shortest escape paths</text><text x="36" y="82" font-size="16" fill="#4a5d68">All paths use the same scale. The hypotenuse has length one.</text>')
 for i,(t,b,label) in enumerate([(28,0,'One circular arc'),(30,0,'Unequal zigzag'),(32,0,'Corner and arc'),(36,0,'Tangent and arc'),(40,0,'Equal zigzag'),(26,1,'Sloping shoulders'),(30,1,'Horizontal top')]):
    col=i%2;row=i//2;X=36+500*col;Y=130+177*row
    emit(f'<text x="{X}" y="{Y}" font-size="17" fill="#16354c" font-weight="bold">{t}°  ·  {"Reflections allowed" if b else "Direct"}</text><text x="{X+445}" y="{Y}" font-size="16" fill="#4a5d68" text-anchor="end">{label}</text>')
    z,u=path(t,b)
    dx=X+222-205*(max(w.real for w in z)+min(w.real for w in z))
    dy=Y+82+205*(max(w.imag for w in z)+min(w.imag for w in z))
    def xy(w):return (dx+w.real*410,dy-w.imag*410)
    def line(seq,color):
        pts=' '.join('%.3f,%.3f'%xy(w) for w in seq)
        emit(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="4" stroke-linecap="round" stroke-linejoin="round"/>')
    line(z,'#134b65')
    for v in u:line(v,'#d35f20')
    for w in [z[0],z[-1]]:
        emit('<circle cx="%.3f" cy="%.3f" r="5" fill="#134b65"/>'%xy(w))
 emit('<g font-size="18" fill="#16354c"><path d="M600 725h65" stroke="#134b65" stroke-width="4"/><text x="685" y="731">Straight segments</text><path d="M600 765h65" stroke="#d35f20" stroke-width="4"/><text x="685" y="771">Circular arcs</text></g></svg>')
