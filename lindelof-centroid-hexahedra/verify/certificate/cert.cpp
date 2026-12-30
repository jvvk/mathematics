// Global enclosure for (c). Compile as IEEE binary64 without contraction.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
struct I {
 double a,b;
 I(double x=0):a(x),b(x){}
 I(double x,double y):a(x),b(y){}
 bool meet(I x)const{return a<=x.b&&b>=x.a;}
 bool cut(I x){a=max(a,x.a);b=min(b,x.b);return a<=b;}
 double mid()const{return (a+b)*.5;}
};
double dn(double a){assert(isfinite(a));return nextafter(a,-INFINITY);}
double up(double a){assert(isfinite(a));return nextafter(a, INFINITY);}
I operator+(I a,I b){return {dn(a.a+b.a),up(a.b+b.b)};}
I operator-(I a,I b){return {dn(a.a-b.b),up(a.b-b.a)};}
I operator-(I a){return {-a.b,-a.a};}
I operator*(I a,I b){double x=a.a*b.a,y=a.a*b.b,z=a.b*b.a,w=a.b*b.b;return {dn(min(min(x,y),min(z,w))),up(max(max(x,y),max(z,w)))};}
I operator/(I a,I b){assert(b.a>0);return a*I(dn(1/b.b),up(1/b.a));}
I sq(I x){I t=x*x;t.a=max(t.a,0.);return t;}
I root(I x){assert(x.a>=0);return {max(0.,dn(sqrt(x.a))),up(sqrt(x.b))};}
const I unit(0,1),two(0,2);
struct Side{
 I H,X2,r,j,k,w,ZZ,XX,P,a,b,U,V,MQ,EQ,DX,QX,YZ;
 I C,M,E,D,B,R,g;
 bool get(I c,I m,I e,bool first){
  C=c;M=m;E=e;
  I S=1-C;
  a=M+E;b=M-E;
  if(!a.cut(two)||!b.cut(two))return false;
  P=a*b;if(!P.cut(sq(M)-sq(E)))return false;
  H=C*P-sq(M-1);
  if(H.b<0)return false;
  H.a=max(H.a,0.);
  X2=S*H/C;
  B=S*M-1;
  if(!X2.cut(unit)||!X2.cut(1-S*sq(E)-sq(B)/C))return false;
  if(((9*C-1)*H-S*sq(M-1)).b<0)return false;
  D=8*M-4-3*S*P;
  if(!D.cut(4*H+S*sq(M)+(3+C)*sq(E)))return false;
  I F=2*M-3*S*P;
  I p=2*(F+3*b-2)/D,q=2*(F+3*a-2)/D;
  if(p.b<0||q.b<0)return false;
  p.a=max(p.a,0.);q.a=max(q.a,0.);
  r=1+2*F/D;
  if(!r.cut(p+q-1))return false;
  if(first&&r.b<0)return false;
  if((sq(r)*X2).a>1)return false;
  j=r-4/D;
  I N=p*q,sum=p+q;
  I disc=sq(12*E/D)+N*(2*sum+N);
  disc.a=max(disc.a,0.);
  I W=(sum-N+root(disc))*.5;
  if(!W.cut({max(p.a,q.a),sum.b}))return false;
  w=W+N;
  k={1,up(1+min(p.b,q.b))};
  I f=unit;g=unit;
  if(W.a>0&&(!k.cut(1+N/W)||!f.cut(p/W)||!g.cut(q/W)))return false;
  if(!w.cut(1+r*k))return false;
  U=a*(1+f*r);V=b*(1+g*r);
  if(!U.cut(two)||!V.cut(two))return false;
  MQ=(U+V)*.5;EQ=(U-V)*.5;
  I M2=M+(a*p+b*q)*.5;
  I B2=r*B+4*C*M/D;
  if(!M2.cut((1+B2)/S))return false;
  if(!B2.cut(S*M2-1))return false;
  R=4*C*P/D;
  I XU=M-1-1.5*(U*(B+C*E)+R*f);
  I XV=M-1-1.5*(V*(B-C*E)+R*g);
  DX=(XU-XV)*.5;QX=(XU+XV)*.5;
  XX=3*H*(1+k*sq(r))-(M-1+k*(M2-1));
  ZZ=(M-1)*(3*B-1)+k*(M2-1)*(3*B2-1);
  YZ=E*((M-1)+k*j*(M2-1));
  return true;
 }
};
#include "tree.h"
