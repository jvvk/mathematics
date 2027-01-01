from analytic import *
def proof(a,r,t,x,y,s,k,l,p,q):
 b=90*D-a/2
 d=(x-p).sin()-s*(p-r).cos()
 gap=s*(2*(x-r).sin()-s)
 R0=(gap+d*d).sqrt()
 S=R0-d
 X=p+R0.asin()
 h=((q-p-a)/2).tan()
 J=q.cos()+h*q.sin()
 H=q.sin()-h*q.cos()
 Q=((b-q-a)/2).tan()
 U=b.cos()+Q*b.sin()
 V=b.sin()-Q*b.cos()
 Y=((J-U)/(V-H)).atan()
 m=(2*k*b.sin()-(b-Y).cos())/(b-q-a).sin()
 assert gap>0 and S>0 and X< p+a <q< Y <q+a<b and J>U and V>H
 assert (q-Y).cos()>(q-X).cos() and (p+a-X).cos()>(p+a-Y).cos()
 assert Y-X>2*(q-p-a),('spacing',a/D,(p-r)/D,(q-t)/D,(Y-X-2*(q-p-a))/D)
 assert m>0 and m<2*(q+a-Y).sin() and (q+a).cos()*Y.cos()>(2*k-Y.sin())*(q+a).sin(),('m',a/D,m/D)
 def test(i,j):
  P=jet(p,i)
  Z=jet(q,j)
  d1=i*(-(x-p).cos()+s*(p-r).sin())
  W=jet(S,-S/R0*d1,(gap/R0**3*d1*d1+i*i*S/R0*d)/2)
  h=((Z-P-a)/2).tan()
  J=Z.cos()+h*Z.sin()
  H=Z.sin()-h*Z.cos()
  Q=((b-Z-a)/2).tan()
  U=b.cos()+Q*b.sin()
  V=b.sin()-Q*b.cos()
  return (W*(1-a.cos()+h*a.sin())-k*J+l*H+norm(U-J,V-H)+2*k*U)[2]
 A=test(1,0);B=test(0,1);C=test(1,1)-A-B
 assert A>0 and 4*A*B>C*C,('hess',a/D,(p-r)/D,(q-t)/D,A,B,C)
def subdiv(x,n):
 for i in range(n):yield R(2*i+1-n,1)/n*x
def check(a,rad,n):
 r=root(a)
 t,x,y,s,k,l=data(a,r)
 X,Y,T,H,J=coords(a,r)
 assert X<H<2*X and 0<J<Y and r>a and t>r+2*a and t+2*a<90*D-a/2
 assert 0<s and 0<k and 2*k<1 and l>0
 for i in subdiv(rad,n):
  for j in subdiv(rad,n):
   proof(a,r,t,x,y,s,k,l,r+i*D,t+j*D)
if __name__=='__main__':
 for z in ['4.84','4.9','5','5.4','5.9']:
  for rad in ['.08','.15','.24','.32']:
   for n in [1,2,4,8,16,32]:
    try:check(R(z,'.001')*D,R(rad),n)
    except AssertionError as e:err=e
    else:print(z,rad,n);break
   else:print(z,rad,err);break
