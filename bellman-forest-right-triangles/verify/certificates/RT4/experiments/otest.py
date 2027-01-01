from over import *
def probe(k,sig,tail):
 z=run(k,guess(k,sig,tail),sig,tail,True)
 def diff(t,P,Q):
    a,b=z[t]
    return 1.e5*(P[0]*b+P[1]*a+z['s']*(Q[0]*(z['c']*a+z['s']*b)+Q[1]*(z['c']*b-z['s']*a))+z['c']*z['x']*(b*z['c']-a*z['s'])-1)
 K,L,R=z['K'],z['L'],z['R']
 print(round(np.degrees(np.arctan(k)),4),np.round([z[t] for t in 'z m l o rr'.split()],5),np.round([diff('a',K,K),diff('b',L,K),diff('C',K,L),diff('j',L,K),diff('d',L,R)],5))
for sig in [1,-1]:
 for tail in [True,False]:
    for t in ([19.43,19.55,19.75,19.8,19.81,19.82,19.83,19.85,19.88,19.90,19.93] if sig==1 else [20.35,20.4,20.45,20.5,20.55,20.58,20.6,20.7,20.85,20.9]):
        try:probe(np.tan(np.radians(t)),sig,tail)
        except:print('fail')
