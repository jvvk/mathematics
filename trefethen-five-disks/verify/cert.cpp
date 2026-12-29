#include "integrals.h"
#include "correction.h"
constexpr int K=8;
double gc[K+1];
void setup(){
 init();
 for(int k=1;k<=K;k++){
 double c=1;for(int j=1;j<=k;j++)c=c*(j+k)/j;
 gc[k]=1.000001/(c*c*(2*k+1));
 }
}
using Box=array<I,5>;
int mode,dim;
double tol;
template<int N>auto calc(Box b,int i){
 array<J<N>,5> x;
 for(int j=0;j<5;j++)x[j]=b[j];
 if(N)x[i].a[1]=I(b[i].h)-b[i].l;
 if(mode==3)return corr(x);
 return abc(x,mode);
}
#include "gl.h"
struct Result{
 I sum;double error=0,cost=0,tiles=0;
 Result operator+(Result y){return {sum+y.sum,error+y.error,cost+y.cost,tiles+y.tiles};}
};
using Orders=array<int,5>;

#include "fast.h"
#include "cfast.h"
I quad(Box& b,Orders n,int i){
 if(i==dim)return calc<0>(b,0).v;
 I a=b[i],s;
 for(auto [x,w]:rules[n[i]]){
 b[i]=a.l+x*(I(a.h)-a.l);s+=w*quad(b,n,i+1);}
 b[i]=a;return s;
}
double exponent;
Result run(Box b,int depth=0){
 I volume=1;for(int i=0;i<dim;i++)volume*=I(b[i].h)-b[i].l; double vol=1;
 for(int i=0;i<dim;i++)vol*=b[i].w();
 double budget=tol*pow(vol*1000,-exponent);
 Orders n{};
 double cost=1,error=0;
 double worst=0;
 int idx=-1;
 if(depth>230){for(auto v:b)fprintf(stderr," %.12g+%.6g",v.l,v.w());abort();}
 try{
 feclearexcept(FE_ALL_EXCEPT);
 auto range=calc<0>(b,0).v;
 assert(!fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
 if(range.w()*vol<1e-23 || range.w()<budget)return {range*volume,0,0,1};
 for(int i=0;i<dim;i++){
 feclearexcept(FE_ALL_EXCEPT);
 auto z=calc<2*K>(b,i);
 bool overflow=fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO);
 double e=0;
 for(int k=1;k<=K;k++){
 e=z.a[2*k].mag()*gc[k];if(overflow||!isfinite(e)||e>1e85){e=1e90*max(1.,z.a[2].mag());break;}
 if(e<=budget){n[i]=k;break;}
 }
 if(!n[i]){
 double score=e;
 if(score>worst){worst=score;idx=i;}
 }
 cost*=n[i];error+=e;
 }
 if(idx<0){
 assert(cost>0 && isfinite(error));
 feclearexcept(FE_ALL_EXCEPT);
 I s=mode==2?bquad(b,n):mode==3?cquad(b,n):quad(b,n,0);
 assert(!fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
 return {s*volume,error*vol,cost,1};
 }
 }catch(Bad&){
 if(mode==2 && b[1].l==0 && b[2].h==1)idx=b[3].w()==1?3:b[1].w()>b[2].w()*.25?1:2;
 else {
 double sc=-1;
 for(int i=0;i<dim;i++){
 double v=b[i].w();
 if(i==0)v*=2;
 if(v>sc){sc=v;idx=i;}
 }
 }
 }
 if(mode==3 && b[0].l<1e-10&& b[1].l==0 && b[2].l==0){
 idx=b[1].w()>=b[2].w()?1:2;
 if(b[0].w()*b[0].w()>b[idx].w())idx=0;
 }
 if(mode==2 && b[0].l<1e-10 && b[1].l==0 && b[2].l==0 && b[3].l==0){
 idx=0;for(int j=1;j<=3;j++)if(b[j].w()>b[idx].w())idx=j;
 }
 if(mode==3&&b[0].h==1)idx=0;
 Box r=b;
 double mid=(b[idx].l+b[idx].h)*.5;assert(mid>b[idx].l&&mid<b[idx].h);
 r[idx].l=b[idx].h=mid;
 return run(b,depth+1)+run(r,depth+1);
}
int main(int argc,char**argv){
 tables();setup();gauss();
 mode=atoi(argv[1]);dim=min(mode+3,5);tol=atof(argv[2]);exponent=atof(argv[3]);assert(argc==4);
 auto start=chrono::steady_clock::now();
 Result total;
 #pragma omp parallel
 {
 fesetround(FE_UPWARD);
 assert(fegetround()==FE_UPWARD);
 #pragma omp for schedule(dynamic)
 for(int h=0;h<(mode==2?248:mode==3?177:128);h++){
 int k=mode==2&&h<128?h/16:mode==2?h-120:h;
 int j=h-33;
 if(mode==3)k=h<37?0:j<128?j/4:j-96;
 Box b;
 for(int i=0;i<5;i++)b[i]=I(0,1);
 b[0]=I(k/128.,(k+1)/128.);
 if(mode==3){b[0]=I(k/48.,(k+1)/48.);if(k>0&&k<32)b[1]=I((j%4)*.25,(j%4+1)*.25);
 if(k==0){ // 18 nested dyadic squares plus center
 double w=ldexp(1.,-(h/2));
 if(h==36)b[1]=b[2]=I(0,w);
 else{b[1]=h%2?I(0,w*.5):I(w*.5,w);b[2]=h%2?I(w*.5,w):I(0,w);}
 }}
 if(!k)b[0].l=0x1p-57;
 if(k==127&&mode!=3)b[0].h=1-0x1p-16;
 if(mode==2&&k<8)b[1]=I((h%16)/16.,(h%16+1)/16.);
 Result r=run(b);
 #pragma omp critical
 {
 total=total+r;
 printf("%3d %.12g %.12g %.4g %.0f %.0f %.2f\n",k,r.sum.l,r.sum.h,r.error,r.cost,r.tiles,chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
 }
 }
 }
 printf("mode %d tol %.3g exp %.3g validated [%.16g %.16g] error %.8g cost %.0f tiles %.0f time %.2f\n",mode,tol,exponent,total.sum.l,total.sum.h,total.error,total.cost,total.tiles,chrono::duration<double>(chrono::steady_clock::now()-start).count());
}
