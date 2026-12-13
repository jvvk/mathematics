// Exploratory calculation, with vector directions. No roundoff guarantee.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <vector>
using namespace std;
struct Z {double c,s;};
inline Z operator*(Z a,Z b){return {a.c*b.c-a.s*b.s,a.c*b.s+a.s*b.c};}
inline Z unit(Z a){double r=1.5-.5*(a.c*a.c+a.s*a.s);return {r*a.c,r*a.s};}
inline Z dir(double a){return {cos(a),sin(a)};}
inline Z rev(Z a){return {a.c,-a.s};}
inline Z neg(Z a){return {-a.c,-a.s};}
struct E {Z a;double Y;bool up;};
struct Sample {double m,l,r,score,all;};
vector<Sample> run(double beta,double h,int stages,int sign,double W,double win){
 double s=sqrt(1-h*h/4),ch=1+h*h/(2*s*s),sh=h/(s*s),alpha=acos(ch/(1+ch)),ss=sh*sh,cc=ch*ch+1,th=cos(2*alpha);
 auto inc=[&](double a){return 2*asinh(h/(2*s)*sin(a));};
 auto init=[&](double a){return dir(a-asin(h/2*cos(a)));};
 auto endang=[&](Z a){double r=1/(ch+sh*a.s);return Z{a.c*r,(ch*a.s+sh)*r};};
 auto rise=[&](Z a){return log(ch+sh*a.s);};
 double q=atan(s*tan(beta)),p=asin(2*s/h*sinh(inc(q)));
 vector<E> v{{init(-p),0,false},{init(q),-2*inc(q),true},{init(q),-inc(q),true}};
 int width=ceil(W/h),w=ceil(win/h);bool patch=false; Z al=dir(alpha);
 vector<Sample> out(1);
 for(int st=1;st<=stages;st++){
   int N=v.size();vector<int> work;
   auto offer=[&](int i){if((!patch || i!=N-1)&& !v[i].up && v[(i+1)%N].up)work.push_back(i);};
   for(int i=0;i<N;i++)offer(i);
   while(!work.empty()){
    int i=work.back(),j=(i+1)%N; work.pop_back();
    E A=v[i],B=v[j];
    Z H=neg(endang(A.a)*rev(B.a));
    if(H.c<=th)continue;
    if(H.c>al.c+1e-9){puts("narrow");exit(1);}
    double r=1/(cc-ss*H.c);
    Z f{(ss-cc*H.c)*r,2*ch*H.s*r},a=unit(A.a*f),b=unit(neg(endang(a)*H));
    v[i]={a,A.Y,true};v[j]={b,A.Y+rise(a),false};
    offer((i+N-1)%N);offer(j);
   }
   if(patch){
    while(!v.empty()&&!v.back().up)v.pop_back();
    int first=0;while(first<(int)v.size()&&v[first].up)first++;
    v.erase(v.begin(),v.begin()+first); N=v.size();if(N<width*0.62){printf("short %d\n",N);exit(1);}
   }
   vector<E> nxt;nxt.reserve(N*1.63+4);
   auto reflect=[&](Z a,double Y,bool up){nxt.push_back({unit(rev(endang(a))),Y+rise(a),!up});};
   double m=0,l=1e10,r=-1e10;
   for(auto [a,Y,u]:v){
    m+=Y;
    if(!u)reflect(a,Y,u);
    else{
     Z left=a*al,right=neg(endang(left)*al);double z=Y+rise(left);
     reflect(left,Y,true);reflect(right,z,false);l=min(l,z);r=max(r,z);
    }
   }
   out.push_back({m/N,l,r});
   reverse(nxt.begin(),nxt.end());v.swap(nxt);
   if(v.size()>=width){
    patch=true;
    double best=-1e90,t=0,total=0;int j=0,k=width/2-w/2;
    for(int i=0;i<w;i++)t+=v[i+k].Y;
    for(int i=0;i+width<=(int)v.size();i++){
     if(i)t+=v[i+k+w-1].Y-v[i+k-1].Y;
     total+=t; if(t*sign>best){j=i;best=t*sign;}
    }
    out.back().score=best*sign/w;out.back().all=total/w/(v.size()-width+1);v.erase(v.begin(),v.begin()+j);v.resize(width);
   }
 }
 return out;
}
int main(int argc,char**argv){
 int n=atoi(argv[1]);double W=atof(argv[2]),win=atof(argv[3]);
 printf("# h n selection/h^2 drift/h^2 transport/h^2 drift/selection\n");
 for(int a=4;a<argc;a++){
  double h=atof(argv[a]);
  auto hi=run(.45,h,n,1,W,win),lo=run(.45,h,n,-1,W,win);
  double b=0,drift=0;int ct=0;
  for(int i=n/4+1;i<=n;i++){
    b+=(hi[i].score-hi[i].all)-(lo[i].score-lo[i].all);
    drift+=(hi[i].score-hi[i-1].score)-(lo[i].score-lo[i-1].score);ct++;
  }
  printf("%.8g %d %.7g %.7g %.7g %.7g\n",h,n,b/ct/h/h,drift/ct/h/h,(drift-b)/ct/h/h,drift/b);fflush(stdout);
 }
}
