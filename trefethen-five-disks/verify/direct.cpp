#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <chrono>
using namespace std;
const double P=M_PI,H=P/3,T=P/6;
struct R{
 double a,h,r,w,A;
 R(double x):a(x),h(x+H),r(2*cos(h)),w(2*sin(2*h)),A(P-2*h+sin(2*h)){}
};
double f(R i,R j){return acos(clamp((i.r*i.r+j.r*j.r-1)/(2*i.r*j.r),-1.,1.));}
double lim(R i,double theta){
 double x=i.r*cos(theta)-1,y=i.r*sin(theta);
 return (atan2(y,x)-acos(min(1.,sqrt(x*x+y*y)/2)))/2-H;
}
struct Edge{
 double d2,cross,L,F,twice;
 Edge(R i,R j,double t){
  d2=i.r*i.r+j.r*j.r-2*i.r*j.r*cos(t);
  cross=i.r*j.r*sin(t);
  double s=sqrt(max(0.,4-d2)),d=sqrt(d2);
  L=atan2(d,s)+d*s/4;
  twice=i.A+j.A-2*L;
  F=(twice-cross)/2;
 }
};
R unit(0);
double Aint(R a,R b,R c,double x,double y,double z){
 Edge ab(a,b,2*P-x),ac(a,c,y),bc(b,c,z);
 return (1/a.A+1/b.A)/ab.F+(1/a.A+1/c.A)/ac.twice+(1/b.A+1/c.A)/bc.twice;
}
double Bint(R a,R b,R c,double x,double y,double z, int mode=0){
 Edge ab(a,b,x),ac(a,c,2*P-y),bc(b,c,2*P-z);
 double num=Edge(a,unit,x-b.h).F+Edge(b,unit,x-a.h).F;
 double den=ab.F;
 // a at angle 0, b at x, c at -y. right-hand intersection of unit circles a,b
 double t=0.5*sqrt(max(0.,4/ab.d2-1));
 double dx=b.r*cos(x)-a.r,dy=b.r*sin(x);
 double vx=a.r+dx*.5+t*dy-c.r*cos(y),vy=dy*.5-t*dx+c.r*sin(y);
 if(mode==0 && vx*vx+vy*vy<1)
   den=ac.F+bc.F-c.A; // check constant: ac.F+bc.F= (a.A+b.A)/2+c.A-Lac-Lbc-cross/2
 if(mode==2) den=1;
 if(mode==3) num=den;
 return num/den*((1/a.A+1/b.A)/ab.twice+(1/a.A+1/c.A)/ac.F+(1/b.A+1/c.A)/bc.F);
}
using Rule=vector<pair<double,double>>;
Rule gl(int n){
 Rule v;
 for(int i=0;i<n;i++){
 double x=-cos(P*(i+.75)/(n+.5)),dp=0;
 for(int j=0;j<10;j++){
 double p=1,q=0;
 for(int k=1;k<=n;k++){double r=q;q=p;p=((2*k-1)*x*q-(k-1)*r)/k;}
 dp=n*(q-x*p)/(1-x*x);
 double xn=x-p/dp;
 if(abs(xn-x)<1.e-16)break;
 x=xn;
 }
 v.emplace_back((x+1)/2,1/((1-x*x)*dp*dp));
 }
 return v;
}
double run(int n,bool B,int mode,int m){
 auto g=gl(n),u=gl(m);
 for(auto& [t,w] : g){ w*=P/2*sin(P*t); t=.5-.5*cos(P*t); }
 double ans=0;
 #pragma omp parallel for reduction(+:ans) schedule(dynamic)
 for(int k=0;k<n;k++){
 auto [s,ws]=g[k];
 R i(s*T);
 double m1=lim(i,4*H-i.h);
 for(auto [t,wt]:g){
 R j(t*m1);
 double m2=B?lim(i,5*H-f(i,j)-j.h):(4*H-i.h-j.h-f(i,j))/2;
 for(auto [r,wr]:g){
 R l(r*m2);
 R a=B?j:i,b=B?l:j,c=B?i:l;
 double x0=B?a.h+b.h+H:f(a,b);
 double y0=B?f(a,c):a.h+c.h;
 double z0=B?f(b,c):b.h+c.h;
 double D=2*P-x0-y0-z0;
 double sum=0;
 for(auto [p,wp]:u){
 double x=x0+p*D,w=D*(1-p),inner=0;
 if(!B){
 // Symmetry after radial integration would also allow 2 ac terms
 Edge ab(a,b,2*P-x);
 inner=(1/a.A+1/b.A)/ab.F+(1/a.A+1/c.A)/Edge(a,c,y0+p*D).twice+(1/b.A+1/c.A)/Edge(b,c,z0+p*D).twice;
 }else for(auto [q,wq]:u){
 double y=y0+q*w,z=2*P-x-y;
 inner+=wq*Bint(a,b,c,x,y,z,mode);
 }
 sum+=inner*wp*w;
 }
 ans+=2*a.w*b.w*c.w*T*m1*m2*ws*wt*wr*D*sum;
 }
 }
 }
 return ans;
}
int main(int argc,char**argv){
 for(int k=1;k<argc;k++){
 int n=atoi(argv[k]),m=n;
 auto start=chrono::steady_clock::now();
 double a=run(n,false,0,m),b=run(n,true,0,m),base=run(n,true,1,m);printf("base %.15g correction %.15g ",base,b-base);
 printf("%d %.14g %.14g %.14g %.2fs\n",n,a,b,a+b,chrono::duration<double>(chrono::steady_clock::now()-start).count());
 fflush(stdout);
 }
}
