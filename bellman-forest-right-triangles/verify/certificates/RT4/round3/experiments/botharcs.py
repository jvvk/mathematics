from reflect import *
def combined(k,v,m,out=False):
    ca,cb=v;sa=rt(1-ca*ca);sb=rt(1-cb*cb)
    c=1/rt(1+k*k);s=k*c;q=c*s
    n=cb/(c*(1+sb))
    H=(k/c-n)*c*c
    D=1/c-k*H
    l=(k*D-ca/c)/sa
    X=(sa/c-l*ca-k*H)/2
    x=D-X
    h=(1-s*(c*X+s*H))/(c*c)
    K=c*x+s*H;mx=-c*K-s*s*X;my=s*K-q*X
    cd,sd=ang(-mx,h-my,1,-1)
    ce,se=ang(X-mx,H-my,1,1)
    U=cd*c+sd*s-ce*c-se*s
    V=se*c-ce*s-sd*c+cd*s
    p=(se-c*V+s*U)/(c*c)
    J=(cb-k*(sb-sa)-c*U)/c
    f=[p+s*J+k*(ca-cb)+c*V-sb, q*p+2*ca+s*V-ce-c*U]
    return locals() if out else f
if __name__=='__main__':
 for k in [.404,.4045,.405,.4055,.406,.4065,.4069,.407]:
    sol=solve(lambda v:combined(k,v,None),[.134,.134])
    z=combined(k,sol.x,None,True)
    print(k,sol.x,z['cd']-z['ce'],z['ca']-z['cb'],z['p'],z['J'])
