// Build and run with run_cert.sh (see verify/README.md). Use TEST only for preliminary exploration.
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
struct Dir {R c,s;};
Dir dir(R a){return {cos(a),sin(a)};}
Dir operator*(const Dir&a,const Dir&b){return {a.c*b.c-a.s*b.s,a.c*b.s+a.s*b.c};}
Dir normed(Dir a){R k=(3-a.c*a.c-a.s*a.s)/2;return {k*a.c,k*a.s};}
Dir rev(Dir a){return {a.c,0-a.s};}
Dir opp(Dir a){return {0-a.c,0-a.s};}
double sn(const Dir&a){return val(a.s);}
double cs(const Dir&a){return val(a.c);}
struct Edge {int l,r; Dir a; long double err;bool up;};
struct V {int l,r,g,stage;double t;int ok;};
vector<V> nodes;
bool known(int i){
 V &v=nodes[i]; if(!v.ok){v.ok=-1;
 if(v.g>=0 && known(v.l)&&known(v.r)&&known(v.g))v.ok=1;}
 return v.ok==1;
}
int main(int argc,char**argv){
 int stages=atoi(argv[1]),sign=atoi(argv[2]),width=atoi(argv[3]),pad=atoi(argv[4]);
 int rate=atoi(argv[5]),prec=atoi(argv[6]);
 assert(rate==50||rate==100);
 mpfr_set_default_prec(prec);
 R h=R(1)/rate,beta=R(9)/20,s=sqrt(1-h*h/4),ch=1+h*h/(2*s*s),alpha=acos(ch/(1+ch)),pi=4*atan(R(1));
 auto inc=[&](R a){return 2*asinh(h/(2*s)*sin(a));};
 auto init=[&](R a){return a-asin(h/2*cos(a));};
 R sh=h/(s*s),C2=ch*ch+1,S2=sh*sh,C=ch+ch;
 Dir al=dir(alpha);
 auto endang=[&](const Dir &a){R w=ch+sh*a.s;return Dir{a.c/w,(ch*a.s+sh)/w};};
 R q=atan(s*tan(beta)),p=asin(2*s/h*sinh(inc(q)));
 double H0=1./rate,S0=1-H0*H0/4,k=H0/sqrt(S0);
 auto den=[&](const Dir&a){return 1+H0*(sn(a)+H0/2)/S0;};
 auto dx=[&](const Dir&a){return cs(a)/(sqrt(S0)*den(a));};
 auto dy=[&](const Dir&a){return (sn(a)+H0/2)/(sqrt(S0)*den(a));};
 auto rise=[&](Dir const& a){
   double u=den(a)-1,w=0;assert(abs(u)<.022);
   for(int i=10;i>0;--i)w=u*(1./i-w);
   return w;
 };
 auto down=dir(init(0-p)),up=dir(init(q));
 nodes={{0,0,0,0,0,1},{0,0,0,0,rise(down),1},{0,0,0,0,-rise(up),1}};
 vector<Edge> v{{0,1,down,1,false},{1,2,up,1,true},{2,0,up,1,true}};
 long double maxerr=1;
 double unit=1; int shift=0;
 double margin=1,boxmin=1;
 int guards=0,bad=0;
 auto add=[&](int l,int r,Dir a,Dir b,int stage){ // initial up, initial down, stage=0 for rhombus
   double t=nodes[l].t+rise(a);
   assert(abs(nodes[l].t)<5000 && abs(nodes[r].t)<5000);
   assert(sn(a)>.12 && cs(a)>.015 && sn(b)<-.15 && cs(b)>.01);
   assert(t>1e-6 && t>nodes[r].t+1e-6);
   assert(abs(t+rise(b)-nodes[r].t)<1e-6);
   int i=nodes.size();nodes.push_back({l,r,sn(b)< -.86||stage?-1:0,stage,t,0});
   return i;
 };
 auto guard=[&](int i,int z,Dir a,Dir b){
   if(i<3 || nodes[i].g!=-1)return;
   double X=dx(a),Y=-dy(a),x=X+dx(b)/den(a),y=dy(b)/den(a),u=1/(den(a)*den(b));
   assert(sn(a)< -.8599 && cs(a)>.01 && X>0 && X<.6 && Y>.8 && u>1.0001);
   double gap=1;
   for(double j:{2*X,1.01})for(double l:{0.,Y})
     gap=min(gap,u*(1+k*(Y-l))-(x-j)*(x-j)-(y-l)*(y-l));
   boxmin=min(boxmin,gap);
   if(gap<1e-6){if(bad++<5)printf("bad box %g %g %g\n",sn(a),sn(b),gap);return;}
   assert(nodes[z].t<nodes[i].t-1e-5);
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
    Dir H=opp(endang(A.a)*rev(B.a));
    if(cs(H)<=cs(al*al))continue;
    margin=min(margin,min(cs(al)-cs(H),cs(H)-cs(al*al)));
    assert(sn(H)>.85 && margin>1e-12);
    R w=C2-S2*H.c;
    Dir f{(S2-C2*H.c)/w,C*H.s/w},a=A.a*f,b=opp(endang(a)*H);
    assert(sn(endang(a))<.859 && cs(endang(a))>.1);
    guard(A.l,B.r,A.a,B.a);
    int m=add(A.l,B.r,a,b,0);
    long double e=unit+.022*A.err+1.0006*B.err,d=unit+1.001*A.err+.022*B.err;
    maxerr=max({maxerr,e,d});
    v[i]={A.l,m,normed(a),e,true};v[j]={m,B.r,normed(b),d,false};
    offer((i+N-1)%N);offer(j);
   }
   if(patch){
    while(!v.empty()&&!v.back().up)v.pop_back();
    int first=0;while(first<(int)v.size()&&v[first].up)first++;
    v.erase(v.begin(),v.begin()+first);N=v.size();assert(N>=width*0.65);
   }
   vector<Edge> nxt;
   for(auto &E:v){
    maxerr=max(maxerr,unit+1.043*E.err);
    int l=E.l,r=E.r;
    maxerr=max(maxerr,E.err);
    if(!E.up)nxt.push_back({r,l,normed(rev(endang(E.a))),unit+1.022*E.err,true});
    else{
     Dir a=E.a*al,b=opp(endang(a)*al);
     assert(cs(endang(a))>.012 && sn(endang(a))>.865 && sn(b)>-.859);
     int m=add(l,r,a,b,st);
     nxt.push_back({m,l,normed(rev(endang(a))),unit+1.022*E.err,false});
     nxt.push_back({r,m,normed(rev(endang(b))),unit+1.043*E.err,true});
    }
   }
   reverse(nxt.begin(),nxt.end());v.swap(nxt);
   if(v.size()>=width+2*pad){
    patch=true;
    double best=-1e90;int j=-1,w=3*rate;
    for(int i=pad;i+width+pad<=(int)v.size();i++){
     double t=0;for(int l=0;l<w;l++)t+=nodes[v[i+width/2-w/2+l].l].t;
     if(t*sign>best){j=i;best=t*sign;}
    }
    assert(j>=0);v.erase(v.begin(),v.begin()+j);v.resize(width);
   }
   if(maxerr>0x1p100){
     for(auto &e:v)e.err=max(1.L,e.err*0x1p-100);
     shift+=100;maxerr=maxerr*0x1p-100;
   }
   assert(shift+110<prec-180 && maxerr<0x1p10*0x1p100);
   if(st%25==0){printf("stage %d nodes %zu shift %d err %.3Lg\n",st,nodes.size(),shift,maxerr);fflush(stdout);}
 }
 printf("shift %d maxerr %.4Lg margin %.4g boxmin %.4g guards %d bad %d\n",shift,maxerr,margin,boxmin,guards,bad);
 assert(nodes.size()<1000000000);
 for(int j=stages-2;j<=stages;j++){
   int ct=0;double tt=1e9,bb=0;
   for(int i=3;i<nodes.size();i++)if(nodes[i].stage==j && known(i)){
      ct++;tt=min(tt,nodes[i].t);bb=max(bb,nodes[i].t);
   }
   printf("forced stage %d count %d Y %.14g %.14g\n",j,ct,tt,bb);
 }
}
