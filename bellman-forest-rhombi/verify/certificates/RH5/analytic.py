from flint import arb as R,arb_series,ctx
ctx.prec=105
ctx.cap=4
D=R.pi()/180
assert __debug__
def jet(x,v=1,w=0):
 return arb_series([x,v,w],4)
def norm(x,y):return (x*x+y*y).sqrt()
def coords(a,r):
 b=90*D-a/2
 X=1/(2*r.cos())
 q=(X-b.cos())/b.sin()
 t=b-2*q.atan()-a
 Y=b.sin()-q*b.cos()
 g=(t-r-a)/2
 j=(r+a+t)/2
 H=j.cos()/g.cos()
 J=j.sin()/g.cos()
 return X,Y,t,H,J
def formula(a,r):
 X,Y,t,H,J=coords(a,r)
 return norm(2*X-H,J)+norm(H-X,Y-J)
def data(a,r):
 X,Y,t,H,J=coords(a,r)
 x=((2*X-H)/J).atan()
 y=((H-X)/(Y-J)).atan()
 s=((t-y).cos()-(t-x).cos())/((1+(t-r-a).cos())*r.tan())
 return t,x,y,s,x.sin()-s*r.cos(),x.cos()+s*r.sin()
def root(a):
 m=D*(R('18.305')+R('.205')*(R('5.9')-a.mid()/D))
 h=D*R('.012')
 p=m+R(0,h+abs(a-a.mid()))
 for i in range(4):
  g=2*formula(a,jet(p))[2]
  assert g>0
  ar=formula(jet(a),jet(m))[2]-formula(jet(a),m)[2]-formula(a,jet(m))[2]
  p=m-(formula(a.mid(),jet(m))[1]+ar*(a-a.mid()))/g
  if i==0:assert abs(p-m)<h-abs(a-a.mid()),(a/D,p/D,m/D)
  m=p.mid()
 return p
def curvature(a,r):
 f=formula(jet(a),r)
 g=formula(a,jet(r))
 l=formula(jet(a),jet(r))
 v=-(l[2]-f[2]-g[2])/(2*g[2])
 d=formula(jet(a),jet(r,v))
 e=formula(jet(a),jet(r,v+1))
 h=formula(jet(a),jet(r,v-1))
 w=-((e[3]-h[3])/2-g[3])/(2*g[2])
 T,x,y,s,K,B=data(jet(a),jet(r,v,w))
 return [2*q[2] for q in [d,K,B]]
if __name__=='__main__':
 for A in ['4.84','4.9','5','5.5','5.9']:
  for e in [0,'.001','.0001']:
   a=R(A,e)*D
   r=root(a)
   print(A,e,r/D,*(v.str(4) for v in curvature(a,r)))
