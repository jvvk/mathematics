from scipy.optimize import linprog
import numpy as np
def probe(k,h=.12,low=1.077):
 t=np.arctan(k);c=np.cos(t);s=np.sin(t);q=s*c;M=(np.pi/2+t)/2
 a,b=np.cos(M),np.sin(M)
 p,J,S,U,V=np.eye(5)
 x=c*(J+a*U+b*V);y=p+s*J+c*(b*U-a*V)
 rows=[(x,y),(x+c*(s*p+J),y-s*(s*p+J)),(q*p+2*c*J+2*b*U+2*a*V,c*c*p)]
 ang=np.radians(np.arange(38,92,.125))
 A=np.vstack([X*np.cos(ang[:,None])+Y*np.sin(ang[:,None]) for X,Y in rows])
 B=np.ones(len(A))
 def add(row,b=0):
    nonlocal A,B
    A=np.vstack([A,row]);B=np.r_[B,b]
 add(S*np.cos(h)-U);add(V-S*np.sin(h));add(-V-S*np.sin(h));add(-p-J-S,-low)
 for u in np.linspace(-h,h,21):add(U*np.cos(u)+V*np.sin(u)-S)
 for row in [p+J+S,p,J,S,V,x,rows[2][0],rows[1][0],rows[2][1],rows[1][1]]:
    print(' '.join('%.6f'%(sign*linprog(sign*row,A,B,bounds=[(0,None)]*4+[(None,None)]).fun) for sign in [1,-1]))
if __name__=='__main__':
 for k in [.36316,.3673,.37150]:
    print(k);probe(k,.13,1.07748+(k-.36316)*.11)

