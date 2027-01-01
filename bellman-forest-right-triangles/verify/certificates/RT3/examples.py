"""Illustrative paths from the exact prescriptions. Print SVG to stdout."""
from audit import *
from verifyband import fit
import math
def arc(Z,R,a,b):
    return Z+R*1j*np.exp(-1j*np.linspace(a,b,101))
def thinparts(k,m):
    x=v(bracket(I(round(S*k)),m))
    z=xyz(k,x,m,True)
    h=z['h'];c=z['c']
    d,a,b,H,A,B=[angle(z['c'+j]) for j in 'dabHAB']
    def circle(j,r,u,v):return arc(complex(*z[j]),r,u,v)
    right=[[1j*h],circle('M',1,d,a),circle('L' if m=='S' else 'N',1 if m=='S' else 1/c,a,b),[x]]
    left=right if m=='S' else [[1j*h]]+([circle('U',1/c,H,A)] if m=='D0' else [])+[circle('L',1,A,B),[z['y']]]
    return [-np.conj(p[::-1]) for p in left[::-1]]+right[1:]
def bandparts(k):
    z,u=fit(I(round(k*S)))
    a,b=[angle(v(z[j])) for j in ['ca','cb']]
    A,F,h,L,B,x,y,X,H,U,V=[v(u[j]) for j in 'A F h L B x y X H U V'.split()]
    return [[-y],[-L+1j*B],-arc(A+1j*F,1/v(z['s']),b,a).conj(),[1j*h],[X+1j*H],[U+1j*V],[x]]
def parts(k,m):
    z=fun(k,guess(k,m),m,True)
    h,X,H,x,c=[z[j] for j in 'h X H x c'.split()]
    a,b,d=[angle(z['c'+j]) for j in 'abd']
    p=[[z.get('z',0)+1j*h]]
    if m<6:
        M=z['mx']+1j*z['my']
        p+=[arc(M,1,d,angle(z['ce']) if m==5 else a)]
        if m<=2:p+=[arc(z['lx']+1j*z['ly'],1,a,b)]
    p+=[[X+1j*H]]
    if m>=5:p+=[arc(-X-k*H+1j*(H-k*z['D']),1/c,a,b)]
    p+=[[x]]
    return [-np.conj(j[::-1]) for j in p[::-1]]+p
def render(i,name,k,p):
    pp=np.concatenate(p).astype(complex)
    mx=pp.real.min();my=pp.imag.min()
    w=pp.real.max()-mx;h=pp.imag.max()-my
    scale=min(296/w,146/h)
    def point(z):
        return '%.3f %.3f'%(167+scale*(z.real-mx-w/2),184-scale*(z.imag-my))
    print('<g transform="translate(%s %s)">'%(334*(i%3),202*(i//3)))
    print('<text x="167" y="23" text-anchor="middle">%s  ·  k = %g</text>'%(name,k))
    print('<path d="M%s" stroke="#183958"/>'%' L'.join(map(point,pp)))
    for row in p:
        if len(row)>1:print('<path d="M%s" stroke="#d64e16" stroke-width="5"/>'%' L'.join(map(point,row)))
    print('</g>')
print('<svg xmlns="http://www.w3.org/2000/svg" width="1002" height="606" font-size="16" font-family="sans-serif"><rect width="100%" height="100%" fill="#ffffff"/><g fill="#183958" stroke-width="3" stroke-linejoin="round" stroke-linecap="round"><style>path{fill:none}</style>')
render(0,'Direct D0',.045,thinparts(.045,'D0'))
render(1,'Direct D1',.22,thinparts(.22,'D1'))
render(2,'Direct',.345,bandparts(.345))
for i,(m,k) in enumerate([(2,.31),(3,.35),(4,.39),(5,.405),(6,.46)]):
    render(3+i,'Both '+str(m),k,parts(k,m))
render(8,'Both',.98,[[0],[1-.98j/3],[2],[3-.98j/3]])
print('</g></svg>')
