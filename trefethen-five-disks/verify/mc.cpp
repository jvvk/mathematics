#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <cstdlib>
using namespace std;
struct Point{
 double x,y,t,h;
 bool operator<(Point b)const{return t<b.t;}
};
struct Arc{double start,width,floor,weight;};
int trial(mt19937_64& e){
 auto u=[&](){return (e()>>11)*0x1p-53;};
 Point p[4];
 Arc g[4];
 double minradius=1;
 for(int n=0;n<=4;n++){
  sort(p,p+n);
  int m=0;double area=0;
  if(!n){g[m++]={0,2*M_PI,0,2*M_PI};area=2*M_PI;}
  for(int i=0;i<n;i++){
   Point a=p[i],b=p[(i+1)%n];
   double w=b.t-a.t+(i==n-1?2*M_PI:0)-a.h-b.h;
   if(w<=0)continue;
   // Necessary radial condition from the triangle inequality and angular separation
   double r=max(1-minradius,2*cos(min(M_PI/2,M_PI/3+w/2)));
   g[m++]={a.t+a.h,w,r*r,w*(1-r*r)};
   area+=w*(1-r*r);
  }
  if(!m)return n;
  if(n==4)return 5;
  for(;;){
   double v=u()*area;
   int k=0;
   while(k+1<m && v>g[k].weight){v-=g[k].weight;k++;}
   double t=g[k].start+g[k].width*u(),z=g[k].floor;
   double r=sqrt(z+(1-z)*u());
   double x=r*cos(t),y=r*sin(t);
   bool ok=true;
   for(int i=0;i<n;i++){
    double dx=p[i].x-x,dy=p[i].y-y;
    if(dx*dx+dy*dy<1){ok=false;break;}
   }
   if(ok){
    minradius=min(r,minradius);
    p[n]={x,y,atan2(y,x),acos(r/2)};
    break;
   }
  }
 }
 abort();
}
int main(int argc,char**argv){
 int count[6]={},batches=atoi(argv[1]);
 #pragma omp parallel for schedule(dynamic) reduction(+:count[:6])
 for(int b=0;b<batches;b++){
  mt19937_64 e(69912103+b);
  for(int n=0;n<100000;n++)count[trial(e)]++;
 }
 for(int n=0;n<=5;n++)printf("%d %d %.9f\n",n,count[n],count[n]/(batches*1e5));
}
