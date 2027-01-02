#include "cost.h"
// upper replacement error per q including 6/4
I residue(I y,I w,I R){
 I b=F/2+d(F,y), v=negexp(y/2), u=negexp(y);
 I s=up(d(2*F,w)+2*b+2*(sq(b)+sq(d(F,y))),6)+m(2*F+4*b,15*F/100)+d(6*F/10,w);
 I mix=d(m(m(5*F/100,v),s)+up(u,5),ml(y,y));
 I H=d(sq(A),y)+d(F,ml(w,ml(y,y)))+d(1000*u,ml(y,y));
 I V=m(174*F/1000,H)+m(55*F/1000,sq(d(2*F,ml(w,y))));
 I r=180*F/100;
 I pair=d(d(m(sq(r),H)+m(r,V),C)+up(m(r+74*F/100,H)+V,6),A);
 return m(m(15*F/10,R+694*F/1000),2*mix+m(u,pair));
}
I G(I t,I y,I w){ // ramp average upper; t=x-2y
 I x=t+2*y;
 if(t>=2*w){
  I h=2*lnup(2*x-2*y-w,2*y+w)+up(sq(d(w,y)),12);
  return d(h,x);
 }
 I a=cb(t);
 if(t>w)a-=2*ml(ml(t-w,t-w),t-w);
 return d(a,6*ml(ml(y,w),ml(y,w)));
}
struct Group{I v,a,b,top;}; // left v, sum 1/p, sum 1/(p-1)
constexpr I cut=14*F;
struct Table{
 I step;
 vector<Group> sums;
 Table(I st):step(st){
  for(auto p:primes){
   if(p.u<cut){
    I t=p.p<1000?p.l:p.l/step*step;
    if(sums.empty()||t!=sums.back().v)sums.push_back({t,0,0,0});
    sums.back().top=p.u;
    sums.back().a+=up(F,p.p);
    sums.back().b+=up(F,p.p-1);
   }else {assert(p.l>=cut);break;}
  }
 }
};
I ramp(I x,I y,I w){
 return x<=y?0:x>=y+w?F:dl(x-y,w);
}
I mainterm(I R,I z,I y,I w,Table const& tab,bool more){
 I h=tab.step,U=R-2*y;
 vector<I> T; // 6/4 normalized convolution upper at x = i*h + 2y
 I c[5]={R+694*F/1000,-R-693147180559LL-F,F/2,up(F,6),up(F,3)};
 I r[5],b[5],D[5]={};
 for(int j=0;j<5;++j){
  int a=j+2;
  r[j]=negexp(a*h);
  b[j]=up(F-(r[j]-500),a);
 }
 I er=residue(y,w,R);
 for(I i=0;i<=(U-z+h-1)/h;++i){
  I g=G(i*h,y,w),t=0;
  for(int j=0;j<5;j++){
   bool neg=j==1;
   // signed convolution with individual exponential
   D[j]=m(neg?r[j]-500:r[j],D[j])+m(m(neg?b[j]-1000:b[j],c[j]),g);
   t+=D[j];
  }
  T.push_back(er+m(max(I(0),t),15*F/10));
 }
 auto f=[&](I v)->I{
  if(v>=U)return 0;
  return m(T[up(U-v,h)],F-ramp(v,y,w)/3);
 };
 I sum=0;
 for(auto q:tab.sums){
  if(q.top<z)continue;
  if(q.v>=U)break;
  I val=f(max(z,q.v));
  if(more)val+=m(val,d(F,dl(F,negexp(q.v))-2*F));
  sum+=m(q.a,val);
 }
 if(U>cut){
  for(I v=max(cut,z);v<U;v+=h)sum+=m(f(v),d(h,v));
  sum+=m(f(max(cut,z)),26*F/100000);
 }
 return more?m(1000001*F/1000000,sum):sum;
}
