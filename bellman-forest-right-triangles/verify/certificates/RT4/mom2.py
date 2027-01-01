from mom import *
def data(k,h=.125,n=20):
 t=np.arctan(k);c=np.cos(t);s=np.sin(t);q=s*c;M=(np.pi/2+t)/2
 a,b=np.cos(M),np.sin(M)
 w=np.linspace(-h,h,2*n+1)
 p,J=np.eye(2,len(w)+2)
 U=np.r_[0,0,np.ones(len(w))];V=np.r_[0,0,w]
 W=p+J+np.r_[0,0,np.hypot(1,w)]
 x=c*(J+a*U+b*V);y=p+s*J+c*(b*U-a*V)
 R=x+c*(s*p+J),y-s*(s*p+J)
 F=q*p+2*c*J+2*b*U+2*a*V,c*c*p
 rows=[(x,y),R,F]
 A=[];B=[]
 def add(row,b):A.append(row);B.append(b)
 for X,Y in rows:
    for r in np.arange(.10,1.15,.005):
        add(X*r+Y,np.hypot(1,r))
 for i in w:
    add(R[0]*(a-b*i)+R[1]*(b+a*i)+np.r_[0,0,np.maximum(0,w-i)+s*np.maximum(0,-w-i)],np.hypot(1,i))
 return locals()
if __name__=='__main__':
 for k in [.36316,.3673,.37150]:
    h=data(k);globals().update(h)
    add(-W,-(1.07748+(k-.36316)*.11))
    print(k)
    for row in [W,p,J,U,V,x,*F,*R,F[0]*b-F[1]*a,R[1]*a-R[0]*b]:
        print(' '.join('%.7f'%(sign*linprog(sign*row,A,B).fun) for sign in [1,-1]))

