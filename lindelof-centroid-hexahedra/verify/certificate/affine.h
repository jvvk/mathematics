// First order Taylor models in 3 variables, coefficients normalized to unit box
struct A {
 I v[4]; double e;
 A(double x=0):v{x},e(0){}
 A(I x,int j):v{x.mid()},e(0){v[j]=(x.b-x.a)*.5;}
 I t() const{return I(mag(v[1]))+mag(v[2])+mag(v[3]);}
 I d() const{return t()+e;}
 I range()const{double r=d().b;return v[0]+I(-r,r);}
};
A operator+(A a,A b){for(int i=0;i<4;i++)a.v[i]=a.v[i]+b.v[i];a.e=up(a.e+b.e);return a;}
A operator-(A a,A b){for(int i=0;i<4;i++)a.v[i]=a.v[i]-b.v[i];a.e=up(a.e+b.e);return a;}
A operator*(A a,A b){
 A c;
 c.v[0]=a.v[0]*b.v[0];
 for(int i=1;i<4;i++)c.v[i]=a.v[i]*b.v[0]+b.v[i]*a.v[0];
 c.e=(I(a.e)*mag(b.v[0])+I(b.e)*mag(a.v[0])+a.d()*b.d()).b;
 return c;
}
A operator*(double b,A a){for(auto &x:a.v)x=b*x;a.e=up(a.e*abs(b));return a;}
A operator/(A a,A b){
 A c;
 assert(b.range().a>0);
 c.v[0]=a.v[0]/b.v[0];
 for(int i=1;i<4;i++)c.v[i]=(a.v[i]-b.v[i]*c.v[0])/b.v[0];
 c.e=((a.e+I(b.e)*mag(c.v[0])+b.d()*c.t())/b.range().a).b;
 return c;
}
A root(A a){
 A c;
 assert(a.range().a>0);
 c.v[0]=root(a.v[0]);
 for(int i=1;i<4;i++)c.v[i]=a.v[i]/(2*c.v[0]);
 c.e=((a.e+c.t()*c.t())/(root(a.range())+c.v[0]-c.t())).b;
 return c;
}
struct Taylor{
 A out[7];
 bool ready=false;
 bool get(I ci,I mi,I ei,bool first,Side &s){
  A C(ci,1),M(mi,2),E(ei,3);
  A S=1-C,P=M*M-E*E;
  A D=8*M-4-3*S*P;
  if(D.range().a<=0)return true;
  A F=2*M-3*S*P;
  A p=2*(F+3*(M-E)-2)/D,q=2*(F+3*(M+E)-2)/D;
  if(p.range().b<0||q.range().b<0)return false;
  A r=1+2*F/D;
  if(first&&r.range().b<0)return false;
  A j=r-4/D;
  A N=p*q, sum=1+r,df=12*E/D;
  A disc=df*df+N*(2*sum+N);
  if(disc.range().a<=0)return true;
  A W=.5*(sum-N+root(disc));
  if(W.range().a<=0)return true;
  A w=W+N,k=1+N/W,B=S*M-1;
  A M2=M+.5*(M*sum-E*df);
  A MQ=M+(M2-M)*r/W;
  A T=1+(j-1)*r/W;
  A EQ=E*T;
  if(!s.MQ.cut(MQ.range())||!s.EQ.cut(EQ.range())||!s.U.cut((MQ+EQ).range())||!s.V.cut((MQ-EQ).range()))return false;
  A R=4*C*P/D;
  if((D*W).range().a<=0)return true;
  A DX=-1.5*E*(T*B+C*MQ-6*R/(D*W));
  A QX=M-1-1.5*(MQ*B+C*E*EQ+R*sum/(2*W));
  A B2=r*B+4*C*M/D;
  A ZZ=(M-1)*(3*B-1)+k*(M2-1)*(3*B2-1);
  A YZ=E*((M-1)+k*j*(M2-1));
  A H=C*P-(M-1)*(M-1);
  A XX=3*H*(1+k*r*r)-(M-1+k*(M2-1));
  if(!s.H.cut(H.range())||!s.QX.cut(QX.range())||!s.DX.cut(DX.range())||!s.ZZ.cut(ZZ.range())||!s.XX.cut(XX.range())||!s.YZ.cut(YZ.range()))return false;
  if(H.range().a<=0)return true;
  A h=root(H);
  if(h.range().a<=0||(w*h).range().a<=0)return true;
  out[0]=MQ;out[1]=EQ;out[2]=QX/h;out[3]=DX/h;out[4]=ZZ/(w*h);out[5]=XX/(w*h);out[6]=YZ/(w*h);
  ready=true;return true;
 }
};
