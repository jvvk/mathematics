"""Claude's independent numeric check (exits non-zero on failure; rejects complex reconstructions) of PROOF.md (c) one-end formulas (transcribed from the text, not Codex code).
No assert is used, so running with -O is safe.
against direct geometry: unit sphere at origin, pentagon planes A+-.x=1, A+-=(0,+-s,-c)."""
import mpmath as mp, random
mp.mp.dps=50
V3=lambda *a: mp.matrix(list(a))
dot=lambda p,q: sum(p[i]*q[i] for i in range(3))
cross=lambda p,q: V3(p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0])
def pt(sgn,t,nrm,s,c,S):  # point on pentagon sgn at height t lying on plane nrm.x=1
    Y=sgn*mp.mpf(1.5)*s*t; Z=(mp.mpf(1.5)*S*t-1)/c
    return V3((1-nrm[1]*Y-nrm[2]*Z)/nrm[0],Y,Z)
def centroid(poly,nrm):
    O=poly[0]; tot=0; acc=V3(0,0,0)
    for i in range(1,len(poly)-1):
        A=dot(cross(poly[i]-O,poly[i+1]-O),nrm)/2; tot+=A; acc+=A*(O+poly[i]+poly[i+1])/3
    return acc/tot, tot
def formulas(C,M,E):
    S=1-C; s=mp.sqrt(S); c=mp.sqrt(C); a=M+E; b=M-E; P=a*b; B=S*M-1; H=C*P-(M-1)**2
    X=mp.sqrt(S*H/C); D=8*M-4-3*S*P; F=2*M-3*S*P; r=1+2*F/D; j=r-4/D; B2=r*B+4*C*M/D; M2=(1+B2)/S
    p=2*(F+3*b-2)/D; q=2*(F+3*a-2)/D; N=p*q; W=(p+q-N+mp.sqrt((p-q)**2+N*(2*p+2*q+N)))/2
    f=p/W; g=q/W; k=1+N/W; u=1+r*f; v=1+r*g; w=1+r*k; U=a*u; Vv=b*v; R=4*C*P/D
    XU=M-1-mp.mpf(1.5)*(U*(B+C*E)+R*f); XV=M-1-mp.mpf(1.5)*(Vv*(B-C*E)+R*g)
    T0=1+(j-1)*r/W; MQ=M+(M2-M)*r/W; EQ=E*T0
    QX=M-1-mp.mpf(1.5)*(MQ*B+C*E*EQ+R*(1+r)/(2*W)); DX=-mp.mpf(1.5)*E*(T0*B+C*MQ-6*R/(D*W))
    ZZ=(M-1)*(3*B-1)+k*(M2-1)*(3*B2-1); XX=3*H*(1+k*r*r)-(M-1+k*(M2-1)); YZ=E*((M-1)+k*j*(M2-1))
    return dict(X=X,H=H,P=P,n2=V3(r*X,s*j*E,B2/c),U=U,V=Vv,XU=XU,XV=XV,MQ=MQ,EQ=EQ,QX=QX,DX=DX,k=k,r=r,w=w,
                ZZ=ZZ,XX=XX,YZ=YZ,D=D)
def geometry(C,M,E,fm):
    S=1-C; s=mp.sqrt(S); c=mp.sqrt(C); a=M+E; b=M-E; B=S*M-1
    X=mp.sqrt(1-S*E*E-B*B/C)               # |n|=1, own formula (not SH/C)
    n=V3(X,s*E,B/c); L=V3((1+B/C)/X,0,-1/c); Pp=pt(1,a,n,s,c,S); Pm=pt(-1,b,n,s,c,S)
    gc,At=centroid([L,Pp,Pm],n); errT=mp.norm(gc-n)  # centroid condition of the triangle (should be automatic)
    d=cross(Pp,Pm); n2=n-2*dot(n,d)/dot(d,d)*d   # other unit normal through line P+P-
    def res(U,Vv):
        Qp=pt(1,U,n2,s,c,S); Qm=pt(-1,Vv,n2,s,c,S); gq,_=centroid([Pp,Qp,Qm,Pm],n2); e=gq-n2; return [e[1],e[2]]
    U,Vv=mp.findroot(res,(fm['U']*(1+mp.mpf(random.uniform(-.02,.02))),fm['V']*(1+mp.mpf(random.uniform(-.02,.02)))))
    if abs(mp.im(U))+abs(mp.im(Vv))>mp.mpf(10)**-30: raise ValueError('complex reconstruction')
    U,Vv=mp.re(U),mp.re(Vv)
    Qp=pt(1,U,n2,s,c,S); Qm=pt(-1,Vv,n2,s,c,S); gq,Aq=centroid([Pp,Qp,Qm,Pm],n2)
    sc=lambda Xp: c*Xp/s
    polys=[lambda m:(m[2]+c)*(3*m[2]-1/c), lambda m:3*m[0]**2-(1+m[2]/c), lambda m:m[1]*(m[2]+c)]
    mom=[At*pl(n)+Aq*pl(n2) for pl in polys]
    return dict(errT=errT,errQ=mp.norm(gq-n2),n2=n2,U=U,V=Vv,xL=sc(L[0]),xU=sc(Qp[0]),xV=sc(Qm[0]),k=Aq/At,mom=mom,X=X)
import sys
random.seed(11); worst={}; momratio={}; ntested=0; nskip=0; nadm=0
for i in range(90):
    C=mp.mpf(random.choice([0.2,0.35,0.5])); M=mp.mpf(random.uniform(.6,1.8)); E=mp.mpf(random.uniform(-.6,.6))
    fm=formulas(C,M,E)
    if not(fm['H']>0 and fm['D']>0): continue
    try: g=geometry(C,M,E,fm)
    except (ValueError, ZeroDivisionError): nskip+=1; continue   # findroot found no real root
    if any(abs(mp.im(z))>mp.mpf(10)**-30 for z in [g['xU'],g['xV'],g['k']]): nskip+=1; continue
    ntested+=1
    # The identities are algebraic, so every real sample tests them; count separately the samples that are also
    # geometrically admissible (heights in (0,2), p,q > 0, H > 0, the bound |L| <= 3).
    Sx=1-C; pp=2*(2*M-3*Sx*fm['P']+3*(M-E)-2)/fm['D']; qq=2*(2*M-3*Sx*fm['P']+3*(M+E)-2)/fm['D']
    hts=[M+E,M-E,g['U'],g['V']]
    if all(0<h<2 for h in hts) and pp>0 and qq>0 and fm['H']>0 and (9*C-1)*fm['H']>=Sx*(M-1)**2: nadm+=1
    sH=mp.sqrt(fm['H'])
    diffs=dict(X2=abs(g['X']**2-(1-C)*fm['H']/C), triC=g['errT'], quadC=g['errQ'], n2=mp.norm(g['n2']-fm['n2']),
      U=abs(g['U']-fm['U']), V=abs(g['V']-fm['V']), xL=abs(g['xL']-(M-1)/sH),
      xU=abs(g['xU']-fm['XU']/sH), xV=abs(g['xV']-fm['XV']/sH), k=abs(g['k']-fm['k']),
      MQ=abs((g['U']+g['V'])/2-fm['MQ']), EQ=abs((g['U']-g['V'])/2-fm['EQ']),
      QX=abs((g['xU']+g['xV'])/2-fm['QX']/sH), DX=abs((g['xU']-g['xV'])/2-fm['DX']/sH),
      Pw_UV=abs(fm['P']*fm['w']-fm['U']*fm['V']))
    for kk,vv in diffs.items(): worst[kk]=max(worst.get(kk,0),vv)
    for idx,J in enumerate(('ZZ','XX','YZ')):
        den=fm['P']*fm[J]/sH
        if abs(den)>1e-8: momratio.setdefault((float(C),J),[]).append(mp.re(g['mom'][idx]/den))
print('real algebraic samples tested:',ntested,' of which geometrically admissible:',nadm,' skipped (no real root / complex):',nskip)
bad=[]
for kk,vv in worst.items():
    print('max |geometry - formula| %-6s %.2e'%(kk,vv))
    if vv>1e-40: bad.append(kk)
for key,lst in sorted(momratio.items()):
    sp=float(max(lst)-min(lst)); print('moment ratio c_J(C), C=%.2f J=%s: n=%d spread=%.2e mean=%.10f'%(key[0],key[1],len(lst),sp,float(sum(lst)/len(lst))))
    if sp>1e-40 or len(lst)<10: bad.append(str(key))
if ntested<60: bad.append('too few ends')
if nadm<20: bad.append('too few admissible ends')
if bad: print('FAIL',bad); sys.exit(1)
print('OK')
