#include <cmath>
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <chrono>
#include <mpfr.h>
using namespace std;
// interval operations using fixed upward rounding
struct I{
 double l,h;
 I():l(0),h(0){}
 I(double x):l(x),h(x){}
 I(double a,double b):l(a),h(b){}
 double mag()const{return max(-l,h);}
 double w()const{return h-l;}
};
I operator-(I a){return {-a.h,-a.l};}
I operator+(I a,I b){return {-(-a.l-b.l),a.h+b.h};}
I operator-(I a,I b){return {-(-a.l+b.h),a.h-b.l};}
I operator*(I a,I b){
 if(a.l>=0){
 if(b.l>=0)return {-((-a.l)*b.l),a.h*b.h};
 return {-((-a.h)*b.l),(b.h>=0?a.h:a.l)*b.h};}
 if(a.h<=0)return -((-a)*b);
 if(b.l>=0)return {-((-a.l)*b.h),a.h*b.h};
 if(b.h<=0)return {-((-a.h)*b.l),a.l*b.l};
 return {-max((-a.l)*b.h,(-a.h)*b.l),max(a.l*b.l,a.h*b.h)};
}
I& operator+=(I& a,I b){return a=a+b;}
I& operator-=(I& a,I b){return a=a-b;}
I& operator*=(I& a,I b){return a=a*b;}
struct Bad{};
I inv(I a){if(!(a.l>0))throw Bad{};return {-(-1./a.h),1./a.l};}
I operator/(I a,I b){return a*inv(b);}
I& operator/=(I& a,I b){return a=a/b;}
I sq(I a){return {a.l>=0?-(-a.l*a.l):(a.h<=0?-(-a.h*a.h):0),a.mag()*a.mag()};}
I meet(I a,I b){I r(max(a.l,b.l),min(a.h,b.h));assert(r.l<=r.h);return r;}
I root(I a){assert(a.h>=0); double t=sqrt(max(0.,a.l));return {t==0?0:-((-t)*(1-0x1p-52)),sqrt(a.h)};}
const I PI(0x1.921fb54442d18p+1,0x1.921fb54442d19p+1);
I H,T;
#include <cfenv>
void init(){
 fesetround(FE_UPWARD);
 H=PI/3; T=H*.5;
}
double fac[32],at[512];
// sin using series up to x^23 on [-2,2]; atan table k/128
void tables(){
 mpfr_t x;mpfr_init2(x,100);
 for(int k=0;k<512;k++){
 mpfr_set_d(x,k/128.,MPFR_RNDN);mpfr_atan(x,x,MPFR_RNDN);
 at[k]=mpfr_get_d(x,MPFR_RNDN);
 }
 mpfr_clear(x);
 fac[0]=1;
 for(int i=1;i<=24;i++)fac[i]=fac[i-1]/i;
}
double sine(double x){
 assert(x==0 || abs(x)>0x1p-450);
 double s=x*x,t=-fac[23];
 for(int i=21;i>=3;i-=2)t=((i&2)?-fac[i]:fac[i])+t*s;
 return x*(1+s*t);
}
double arct(double x){
 if(x<0)return -arct(-x);
 if(x>=4)return 1.5707963267948966-arct(1/x);
 int i=int(x*128);
 double y=(x-i/128.)/(1+x*(i/128.)),s=y*y;
 return at[i]+y*(1+s*(-1./3+s*(1./5+s*(-1./7+s/9))));
}
I atanI(I x){return I(arct(x.l),arct(x.h))+I(-5e-15,5e-15);}
I sinI(I x){
 if(x.l< -1.571||x.h>1.571)return {-1,1};
 I a=I(sine(x.l),sine(x.h))+I(-4.e-15*abs(x.l),4.e-15*abs(x.h));
 if(x.h>=1.5707963267948965){a.h=1;a.l=min(a.l,-(-sine(x.h)+4e-15*abs(x.h)));}
 if(x.l<=-1.5707963267948965){a.l=-1;a.h=max(a.h,sine(x.l)+4e-15*abs(x.l));}
 return meet(a,{-1,1});
}
I cosI(I x){return sinI(PI*.5-I(x.l*x.h<=0?0:min(abs(x.l),abs(x.h)),x.mag()));}
I asinI(I x){return atanI(x/root(1-sq(x)));}
I energy(I d,I g){ // E(d), g=sqrt(4-d²)
 if(d.h<=1.5)return atanI(d/g)+d*g*.25;
 if(d.l>0)return PI*.5-atanI(g/d)+d*g*.25;
 return atanI(d/g)+d*g*.25;
}
template<int N>struct J {
 I v;
 I a[N+1];
 J()=default;
 J(I x):v(x),a{}{a[0]=v;}
 J(double x):J(I(x)){}
 void set(I x){v=x;a[0]=x;}
};
template<int N> J<N> operator+(J<N> x,J<N> y){
 x.set(x.v+y.v);for(int i=1;i<=N;i++)x.a[i]+=y.a[i];return x;}
template<int N> J<N> operator-(J<N> x,J<N> y){
 x.set(x.v-y.v);for(int i=1;i<=N;i++)x.a[i]-=y.a[i];return x;}
template<int N> J<N> operator*(J<N> x,J<N> y){
 J<N> z(x.v*y.v);
 for(int i=1;i<=N;i++)for(int k=0;k<=i;k++)z.a[i]+=x.a[k]*y.a[i-k];
 return z;}
template<int N> J<N> operator/(J<N> x,J<N> y){
 I r=inv(y.v);x.set(x.v*r);
 for(int i=1;i<=N;i++){for(int k=1;k<=i;k++)x.a[i]-=x.a[i-k]*y.a[k];x.a[i]*=r;}
 return x;}
#define MIX(op) template<int N> J<N> operator op(I x,J<N> y){return J<N>(x) op y;} template<int N> J<N> operator op(J<N> x,I y){return x op J<N>(y);}
MIX(+) MIX(-) MIX(*) MIX(/)
template<int N> J<N> sq(J<N> x){auto y=x*x;y.set(sq(x.v));return y;}
template<int N> J<N> tight(J<N> x,I y){x.set(meet(x.v,y));return x;}
template<int N> J<N> rt(J<N> x){
 x.set(root(x.v));
 if(N){I u=inv(2*x.v);for(int i=1;i<=N;i++){for(int k=1;k<i;k++)x.a[i]-=x.a[k]*x.a[i-k];x.a[i]*=u;}}
 return x;}
template<int N> J<N> chain(J<N> x,J<N> deriv,I val){
 J<N> z(val);
 for(int i=1;i<=N;i++){
 for(int k=1;k<=i;k++)z.a[i]+=k*x.a[k]*deriv.a[i-k];
 z.a[i]/=i;
 }return z;}
template<int N> J<N> ar(J<N> x){return chain(x,1/(1+sq(x)),atanI(x.v));}
template<int N> J<N> asn(J<N> x){return chain(x,1/rt(1-sq(x)),asinI(x.v));}
template<int N> pair<J<N>,J<N>> sc(J<N> x){
 J<N> s(sinI(x.v)),c(cosI(x.v));
 for(int i=1;i<=N;i++){
 for(int k=1;k<=i;k++){I u=k*x.a[k];s.a[i]+=u*c.a[i-k];c.a[i]-=u*s.a[i-k];}
 s.a[i]/=i;c.a[i]/=i;
 }return {s,c};}
template<int N> J<N> sn(J<N> x){return sc(x).first;}
template<int N> J<N> cs(J<N> x){return sc(x).second;}
template<int N> J<N> E(J<N> d,J<N> g){
 // monotonic endpoint evaluation
 I e=energy(d.v,g.v);
 if(N && d.v.w()>1e-9){
 auto fn=[](double a){return energy(a,root(meet(4-sq(I(a)),{0,4})));};
 e=meet(e,{fn(d.v.l).l,fn(d.v.h).h});}
 return chain(d,g*.5,e);
}
