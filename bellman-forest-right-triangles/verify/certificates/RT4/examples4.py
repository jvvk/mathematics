"""Independent floating path checks. The integer columns are from the rigorous evaluators."""
from bridge4 import *
from insert import runI,guessI
from upper import fun,guessU
import icheck,dcheck,ncheck,bcheck,ucheck,verifyover,cap3,high,wprobe
from bounds import par,val,best
def arc(o,r,a,b):
    start,end=[np.arctan2(*v[::-1]) for v in [a,b]]
    return [o+r*np.array([np.sin(t),np.cos(t)]) for t in np.linspace(start,end,481)]
def symmetric(points):
    a=np.array(points)
    return np.vstack([a[::-1]*[-1,1],a[1:]])
def direct(k,i):
    if i<=6:d=runD(k,guessD(k,i),i,True)
    elif i<=11:d=runN(k,guessN(k,i),i,True)
    elif i<=18:d=runI(k,guessI(k,i),i,True)
    elif i==19:d=runB(k,guessB(k,i),i,True)
    else:
        j=2 if i==20 else 0
        d=fun(k,guessU(k,j),j,True)
        x,H,X,h,T,U,D,f,tau,s,A,a,B,b=[d[v] for v in 'x H X h T U D f tau s A a B b'.split()]
        return np.array([(0,0),(x,H),(X,h),(T,U),add((T,U),scale(f,e(tau)))]+arc((x-k*H,H-k*D),s,(A,a),(B,b))+[(x+D,0)])
    x,y,q,c,s,V,T,Y,A,F,G=[d[v] for v in 'x y q c s V T Y A F G'.split()]
    def path(o,r,a,b):
        return arc(d[o] if type(o)==str else o,r,d[a],d[b])
    L=[T];R=[d.get('Tr',T)]
    if 0<=i<=8:L+=path('U',1/s,'H','A')
    if i<=4:L+=path('L',1,'A','B')
    L.append(V)
    if 7<=i<=11:L+=path('U2',1/s,'F','I')
    if 12<=i<=18:
        if i<=16:L+=path('U3' if i>=13 else 'U2',1/s,'F','r1')
        L+=path((-x,0),1,'r1','r2')
        if i<=14:L+=path('U2',1/s,'r2','I')
    if i==19:L+=path((-x,0),1,'F','B')+[sub(d['start'],(x,0))]
    L.append((y,0))
    if 6<=i<=10:R+=path('base',1,'start','D')
    if 7<=i<=17:R.append(d['K0'])
    if 14<=i<=17:R+=path('Be',1-s,'Zr','Z2')
    if 13<=i<=17:R.append(d['K1'])
    if 8<=i<=15:
        Vc=add(scale(-s,(s*V[0]+c*V[1],c*V[0]-s*V[1])),(-c*c*y,q*y))
        R+=path(Vc,1,'X','X1' if i<=11 else 'C')
    if i<=8:R.append(d['K'])
    if i<4:R+=path('M',1,'C','R')
    if i<=0:R+=path('Q',1/c,'R','G')
    R.append(Y)
    if i==19:R+=path(add(Y,scale(d['d0'],e(G)),scale(-1/c,N(G))),1/c,'G','H')
    R.append((x,0))
    return q*np.vstack([np.array(L[::-1])*[-1,1],R])
def small(k,i,sig):
    d=run(k,guess(k,sig,i),sig,i,True)
    P=[d['L']]
    if i!=3:P+=arc(d['U'],1/d['s'],d['b'],d['a'])
    if i==2:P+=arc(d['U2'],1,d['a'],d['i'])
    P.append(d['K'])
    if i in (1,3):P+=arc(d['V'],1,d['C'],d['D'])
    P.append(d['R'])
    return d['q']*symmetric(P[::sig]+[(d['x'],0)])
def large(k,i):
    R=k+1/k
    if i=='C':
        u=cap3.solve(I(round(k*S)));h=(u.l+u.h)/(2*S)
        _,x,w,D,m,n,ca,sa,cb,sb,p,A=cap3.fun(k,h)
        return symmetric([(0,h),(x,h)]+arc((-x-k*h,h-k*D),k/np.sqrt(1+k*k),(ca,sa),(cb,sb))+[(x+w,0)])
    if i=='W':
        a=wprobe.best(k);X=np.hypot(1,a)/(2*(1+k*a));h=(1-2*X)/R;H=h+a*X;B=X*H/(H+h)
        return symmetric([(0,H),(B,0),(X,h)])
    if i=='P':
        a,b,L=par(k);x=1/(2*b);y=1/a
        return np.array([(0,1),(x,0),(x+y,1),(2*x+y,0)])/(x+y+R)
    return np.array([(0,0),(1,-k/3),(2,0),(3,-k/3)])/(3+k*k/3)
def exact(mode,k,i):
    if mode=='direct':
        if i<=5:return dcheck.test(k,i)
        if i<=11:return ncheck.testN(k,i)
        if i<=18:return icheck.test(k,i)
        if i==19:return bcheck.checkB(k)
        return ucheck.checkU(k,2 if i==20 else 0)
    if mode!='large':return verifyover.test(k,int(mode),i)
    if i=='C':return cap3.verify(k)
    if i=='P':return par(k)[-1]
    if i=='W':
        z=best(k);u=I((z.l+z.h)//2)
        return val(k,u)+high.slope(k,z)/val(k,z)*(z-u)
    return 1/rt(1+k*k/9)
def runall():
    plot=[]
    def example(mode,j,i,show):
        k=j/10**6
        P=direct(k,i) if mode=='direct' else large(k,i) if mode=='large' else small(k,i,int(mode))
        p=exact(mode,I(j*10**9),i)
        length=np.linalg.norm(np.diff(P,axis=0),axis=1).sum()
        a=np.linspace(0,2*np.pi,2401);g=np.zeros_like(a)
        def check(P):
            h=g.copy()
            for X,Y in [(1,k),(-1,1/k),(0,-k-1/k)]:
                h+=np.max(P@np.array([X*np.cos(a)+Y*np.sin(a),Y*np.cos(a)-X*np.sin(a)]),axis=0)
            return h.min()
        u=check(P)
        if mode!='direct':u=min(u,check(P*[-1,1]))
        print(mode,k,i,p.l,p.h,'%.9f %.9f'%(length,u),flush=True)
        assert abs(length-(p.l+p.h)/(2*S))<2e-7 and u>.999999
        if show:plot.append((P,'Direct' if mode=='direct' else 'Both',k,(p.l+p.h)/(2*S)))
    print('case k branch lower_e-15 upper_e-15 chord_length min_grid_support')
    for i,j in enumerate([233211,240000,270000,310000,330000,342700,345000,350000,360000,400000,422000,435000,450000,465000,468800,471000,480000,486000,500000,509000,511000,511310,511338],-1):
        example('direct',j,i,i in (0,7,12,15,17,20))
    for sig,i,j in [(1,3,352742),(1,1,358000),(1,0,361000),(1,2,362500),(-1,2,372000),(-1,0,374000),(-1,1,378000),(-1,3,380258)]:
        example(str(sig),j,i,j in (358000,372000))
    for i,j in [('C',662000),('P',690000),('W',800000),('Z',968000)]:example('large',j,i,True)
    draw(plot)
def draw(plot):
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="1000" viewBox="0 0 1200 1000"><rect width="100%" height="100%" fill="#f6f5ef"/>',
    '<g font-family="Helvetica,Arial,sans-serif" fill="#19344c"><text x="35" y="45" font-size="27" font-weight="bold">Right triangles · selected minimizing paths</text>',
    '<text x="35" y="75" font-size="17">Each path has the same drawing scale. Dots mark endpoints. The triangle hypotenuse is one.</text>']
    for count,(P,kind,k,value) in enumerate(plot):
        l=30+390*(count%3);t=97+220*(count//3)
        X,Y=((P-P.min(0)-np.ptp(P,axis=0)/2)*[310,-310]+[l+174,t+91]).T
        color='#076a6b' if kind=='Direct' else '#9e502c'
        out.append(f'<rect x="{l}" y="{t}" width="355" height="204" rx="9" fill="white"/><text x="{l+16}" y="{t+27}" font-size="16" fill="{color}">{kind} · k = {k}</text>')
        out.append('<polyline fill="none" stroke-linejoin="round" stroke-width="3.5" stroke="'+color+'" points="'+' '.join('%.3f,%.3f'%p for p in zip(X,Y))+'"/>')
        for j in [0,-1]:out.append(f'<circle cx="{X[j]}" cy="{Y[j]}" r="4.8" fill="{color}"/>')
        out.append(f'<text x="{l+16}" y="{t+187}" font-size="16">Length ≈ {value:.7f}</text>')
    open('paths4.svg','w').write('\n'.join(out+['</g></svg>']))
if __name__=='__main__':runall()

