// clang++ -O3 -std=c++17 cert.cpp -o cert -I/opt/homebrew/include -L/opt/homebrew/lib -lmpfr -lgmp
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <mpfr.h>
using namespace std;
#ifdef TEST
using R=double;
double val(R a){return a;}
#else
struct R{
 mpfr_t x;
 R(double a=0){mpfr_init_set_d(x,a,MPFR_RNDN);}
 R(const R& a){mpfr_init_set(x,a.x,MPFR_RNDN);}
 R&operator=(const R& a){mpfr_set(x,a.x,MPFR_RNDN);return *this;}
 ~R(){mpfr_clear(x);}
};
#define OP(o,f) R operator o(const R&a,const R&b){R r;mpfr_##f(r.x,a.x,b.x,MPFR_RNDN);return r;}
OP(+,add) OP(-,sub) OP(*,mul) OP(/,div)
#define FUN(f) R f(const R&a){R r;mpfr_##f(r.x,a.x,MPFR_RNDN);return r;}
FUN(cos) FUN(sin) FUN(sqrt) FUN(atan) FUN(asin) FUN(acos) FUN(tan) FUN(asinh) FUN(sinh)
double val(const R&a){return mpfr_get_d(a.x,MPFR_RNDN);}
#endif
// Fixed small arguments. Avoid platform sin/cos for all comparisons.
double poly(double x,int j){
 assert(abs(x)<1.6);
 double a=1;
 for(int i=24+j;i>=2;i-=2)a=1-a*x*x/(i*(i-1));
 return j?a*x:a;
}
struct Edge {int l,r; R a; double err;bool up;};
struct V {int l,r,g,stage;double t;int ok;};
vector<V> nodes;
bool known(int i){
 V &v=nodes[i]; if(!v.ok){v.ok=-1;
 if(v.g>=0 && known(v.l)&&known(v.r)&&known(v.g))v.ok=1;}
 return v.ok==1;
}
int main(int argc,char**argv){
 int stages=atoi(argv[1]),sign=atoi(argv[2]),width=atoi(argv[3]),pad=atoi(argv[4]);
 mpfr_set_default_prec(768);
 R h=R(2)/25,beta=R(9)/20,s=sqrt(1-h*h/4),ch=1+h*h/(2*s*s),alpha=acos(ch/(1+ch)),pi=4*atan(R(1));
 auto inc=[&](R a){return 2*asinh(h/(2*s)*sin(a));};
 auto init=[&](R a){return a-asin(h/2*cos(a));};
 auto endang=[&](R a){return a+2*atan(h*cos(a)/(2+h*sin(a)));};
 R q=atan(s*tan(beta)),p=asin(2*s/h*sinh(inc(q)));
 double k=.08/sqrt(.9984);
 auto den=[&](double a){return 1+.08*(poly(a,1)+.04)/.9984;};
 auto dx=[&](double a){return poly(a,0)/(sqrt(.9984)*den(a));};
 auto dy=[&](double a){return (poly(a,1)+.04)/(sqrt(.9984)*den(a));};
 nodes={{0,0,0,0,1,1},{0,0,0,0,1/den(val(init(0-p))),1},{0,0,0,0,den(val(init(q))),1}};
 vector<Edge> v{{0,1,init(0-p),1,false},{1,2,init(q),1,true},{2,0,init(q),1,true}};
 double maxerr=1,margin=1,boxmin=1,maxt=0;
 int guards=0,bad=0;
 auto add=[&](int l,int r,double a,double b,int stage){ // initial up, initial down, stage=0 for rhombus
   double t=nodes[l].t/den(a);
   assert(nodes[l].t>1e-100 && nodes[r].t>1e-100);
   assert(a>.12 && a<1.55 && b<-.15 && b> -1.56);
   assert(t<.999999 && t<nodes[r].t*.999999);
   assert(abs(t/den(b)/nodes[r].t-1)<1e-8);
   int i=nodes.size();nodes.push_back({l,r,b< -1.04||stage?-1:0,stage,t,0});
   return i;
 };
 auto guard=[&](int i,int z,double a,double b){
   if(i<3 || nodes[i].g!=-1)return;
   double X=dx(a),Y=-dy(a),x=X+dx(b)/den(a),y=dy(b)/den(a),u=1/(den(a)*den(b));
   assert(a< -1.039 && a> -1.56 && X>0 && X<.6 && Y>.8 && u>1.0001);
   double gap=1;
   for(double j:{2*X,1.01})for(double l:{0.,Y})
     gap=min(gap,u*(1+k*(Y-l))-(x-j)*(x-j)-(y-l)*(y-l));
   boxmin=min(boxmin,gap);
   if(gap<1e-6){if(bad++<5)printf("bad box %g %g %g\n",a,b,gap);return;}
   assert(nodes[z].t>nodes[i].t*1.00001);
   nodes[i].g=z;guards++;
 };
 bool patch=false;
 for(int st=1;st<=stages+1;st++){
   int N=v.size();vector<int> work;
   auto offer=[&](int i){if((!patch || i!=N-1)&& !v[i].up && v[(i+1)%N].up)work.push_back(i);};
   for(int i=0;i<N;i++)offer(i);
   while(!work.empty()){
    int i=work.back(),j=(i+1)%N; work.pop_back();
    Edge A=v[i],B=v[j];
    assert(A.r==B.l && !A.up && B.up);
    R H=pi+endang(A.a)-B.a;
    if(val(H)>=2*val(alpha))continue;
    margin=min(margin,min(val(H)-val(alpha),2*val(alpha)-val(H)));
    assert(margin>1e-12);
    R f=2*atan(1/(ch*tan(H/2))),a=A.a+f,b=endang(a)+H-pi;
    assert(val(endang(a))<1.039);
    guard(A.l,B.r,val(A.a),val(B.a));
    int m=add(A.l,B.r,val(a),val(b),0);
    double e=1+.095*A.err+1.006*B.err,d=1+1.017*A.err+.095*B.err;
    maxerr=max({maxerr,e,d});
    v[i]={A.l,m,a,e,true};v[j]={m,B.r,b,d,false};
    offer((i+N-1)%N);offer(j);
   }
   if(patch){
    while(!v.empty()&&!v.back().up)v.pop_back();
    int first=0;while(first<(int)v.size()&&v[first].up)first++;
    v.erase(v.begin(),v.begin()+first);N=v.size();assert(N>=width*0.75);
   }
   vector<Edge> nxt;
   for(auto &E:v){
    maxerr=max(maxerr,1+1.19*E.err);
    int l=E.l,r=E.r;
    maxerr=max(maxerr,E.err);
    if(!E.up)nxt.push_back({r,l,0-endang(E.a),1+1.09*E.err,true});
    else{
     R a=E.a+alpha,b=endang(a)+alpha-pi;
     assert(val(endang(a))<1.559 && val(endang(a))>1.04 && val(b)>-1.039);
     int m=add(l,r,val(a),val(b),st);
     nxt.push_back({m,l,0-endang(a),1+1.09*E.err,false});
     nxt.push_back({r,m,0-endang(b),1+1.19*E.err,true});
    }
   }
   reverse(nxt.begin(),nxt.end());v.swap(nxt);
   if(v.size()>=width+2*pad){
    patch=true;
    double best=-1e90;int j=-1,w=38;
    for(int i=pad;i+width+pad<=(int)v.size();i++){
     double t=0;for(int l=0;l<w;l++)t+=nodes[v[i+width/2-w/2+l].l].t;
     if(-t*sign>best){j=i;best=-t*sign;}
    }
    assert(j>=0);v.erase(v.begin(),v.begin()+j);v.resize(width);
   }
   if(st%25==0){printf("stage %d nodes %zu err %.3g\n",st,nodes.size(),maxerr);fflush(stdout);}
 }
 printf("maxerr %.4g margin %.4g boxmin %.4g guards %d bad %d\n",maxerr,margin,boxmin,guards,bad);
 assert(maxerr<1e180 && nodes.size()<5000000);
 for(int j=stages-2;j<=stages;j++){
   int ct=0;double tt=1,bb=0;
   for(int i=3;i<nodes.size();i++)if(nodes[i].stage==j && known(i)){
      ct++;tt=min(tt,nodes[i].t);bb=max(bb,nodes[i].t);
   }
   printf("forced stage %d count %d depth %.14g %.14g\n",j,ct,tt,bb);
 }
}
