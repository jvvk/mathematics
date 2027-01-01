from mpmath import mp, mpf, exp, log, quad
mp.dps=40
def BJ(J,v): return (1-exp(-2*J*v))/(6*J*J*v)+(2*J*v-1+exp(-2*J*v))/(2*J*J*v*v)
for A,J,x,y,t0,u0,ulo,uhi in [('5.18','.32','.10','.25','1.28','.30',0,'.348'),('3.99','.17','.057','.1554','2.55','.096',0,'.10')]:
    A,J,x,y,t0,u0,uhi=map(mpf,(A,J,x,y,t0,u0,uhi))
    Bp=A-2*J; a=mpf(4)/3+6*x+2*y; b=mpf(2)/3+4*x; V=(mpf(2)/3+2*x+y)/(4*x*y)
    Q=lambda m:(exp(-(Bp-a)*m)-exp(-(Bp-b)*m))/m
    C=lambda m:(1+1/(3*J))*exp(-Bp*m)+BJ(J,t0)*V*Q(m)
    print('A',A,'Bprime',Bp,'a',a,'b',b,'V',V,'BJ(t0)',BJ(J,t0))
    print('  C(t0)=',C(t0),' 1-exp(-B u0)=',1-exp(-Bp*u0),' 1.09log(1/u0)=',1.09*log(1/u0),'>t0',t0)
    # grid check of e^{-B'u}+C(m(u))<1
    worst=None
    n=20000
    for i in range(1,n+1):
        u=uhi*i/n
        m=t0 if u>=u0 else 1.09*log(1/u)
        marg=(1-exp(-Bp*u)-C(m))/u
        if worst is None or marg<worst[0]: worst=(marg,u)
    print('  min over grid of (1-e^{-B u}-C(m))/u =',worst)
    # alternative: is m(u)=t0 really needed?  what min lambda bound m makes it work at u=uhi and u0
    # optimisation sanity: best achievable with these x,y: check sensitivity to t0
    for dt in ('-0.05','-0.02','0'):
        tt=t0+mpf(dt)
        Cc=(1+1/(3*J))*exp(-Bp*tt)+BJ(J,tt)*V*Q(tt)
        print('   t0',tt,'C',Cc,'margin at u0',1-exp(-Bp*u0)-Cc)
