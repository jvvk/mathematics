#ifdef NDEBUG
#error "assertions are part of the proof: build without -DNDEBUG"
#endif
#include "mainterm.h"
constexpr I cap=100*F;
struct DP{
 I h,L,target,mu=0,var=0;
 Poly P;
 bool ordinary;
 int n,j=0;
 vector<I> u,b,e;
 DP(I L,I step,I T,Poly P,bool ord):h(step),L(L),target(T),P(P),ordinary(ord),n(L/2/h),u(n+1),b(n+1),e(n+1){
  for(int i=0;i<=n;i++)e[i]=negexp((L/2-i*h)/2);
  for(int i=0;i<=n;i++){u[i]=direct(i);b[i]=min(target,u[i]);}
  mono();
 }
 I direct(int i){
  I k=mu+up(i*h,2);
  if(!ordinary&&L>=190*F){
   I R=L+F;
   I x=lnup(10*sq(R))+m(245*F/10000,R)+694*F/1000*j-L/2+i*h;
   return x>=4*F?cap:ex(x);
  }
  I cost=P.val(k,var);
  if(ordinary)cost+=up(5*F,1<<j);
  return fit(min(W(cap),W(m(e[i],m(e[i],cost)))<<j));
 }
 void add(Prime p){
  int s=up(p.u,h);
  ++j;
  mu+=up(p.u,4);
  var+=up(sq(p.u),16);
  for(int i=0;i<=n;i++){
   I x=u[i],t=b[i];
   x=min(cap,x+up(x+(i+s<=n?b[i+s]:target),p.p-2));
   t=i+s<=n&&u[i+s]<cap?min(target,t+up(t+u[i+s],p.p-2)):target;
   if(j<=14){
    I a=direct(i);
    x=min(x,a);t=min(t,a);
   }
   u[i]=x;b[i]=t;
  }
  mono();
 }
 void batch(I logp,I g){ // g >= 1/V-1
  int s=up(logp,h);
  for(int i=n;i>=0;i--){
   u[i]=min(cap,u[i]+m(g,u[i]+(i+s<=n?b[i+s]:target)));
   b[i]=i+s>n||u[i+s]==cap?target:min(target,b[i]+m(g,b[i]+u[i+s]));
  }
  mono();
 }
 I U(I x){int s=up(x,h);return s>n?cap:u[s];}
 void mono()const{for(int i=0;i<n;i++)assert(u[i]<=u[i+1]&&b[i]<=b[i+1]);}
};
struct Result{I L,z,S,D,E,T,N,loss,gap;int Z;};
Result trial(I L,I R,int Z,I w,I delta,Table const&tab,bool show,I zz=0){
 I z=zz?zz:lnr(Z,1),y=up(R-z,3),h=tab.step;
 assert(z>3*F&&y>=85*F/10&&z+F<y&&R<=L+F);
 if(L>=190*F)assert(z*1000==98*L);
 for(auto p:primes){if(p.l>=z)break;assert(p.u<z);}
 bool more=L>=36*F;
 I T=mainterm(R,z,y,w,tab,more);
 Poly P=L>=190*F?Poly{}:price(L,R,z,y,w,delta,more);
 DP ord(L,h,F,{192*F/100,442*F/100},true);
 DP sw(L,h,T,P,false);
 I V=F,best=cap,vr=F,where=z;
 auto test=[&](I x){
  I v=T+sw.u[0];
  if(v>F/2||x>=y)return false;
  if(m(v,vr)<best)best=m(v,vr),where=x;
  return true;
 };
 I group=L<110*F?F/32:F/16;
 int i=0;
 for(int seg=0;seg<2;seg++){
  if(seg&&!more)break;
  auto update=[&](I x,I g,I rr){
   if(!seg){
    ord.batch(x,g);
    V=dl(V,F+g);
   }else vr=m(vr,rr);
   sw.batch(x,g);
   return !seg||test(x);
  };
  bool ok=true;
  I end=seg?y:z;
  while(i<(int)primes.size()&&primes[i].u<cut&&primes[i].l<end){
   auto p=primes[i];
   assert(p.u<end);
   if(p.p<200){
    if(!seg){
     V=V*(p.p-2)/(p.p-1);
     ord.add(p);
    }else vr=up(W(vr)*(p.p-2),p.p-1);
    sw.add(p);++i;
    if(seg&&!test(p.u)){ok=false;break;}
   }else{
    I x=p.u+group,g=F,rr=F;
    while(i<(int)primes.size()&&primes[i].u<=x&&primes[i].u<cut&&primes[i].l<end){
     assert(primes[i].u<end);
     int a=primes[i++].p;
     rr=up(W(rr)*(a-2),a-1);
     g=up(W(g)*(a-1),a-2);
    }
    if(!update(x,g-F,rr)){ok=false;break;}
   }
  }
  I start=seg?max(cut,z):cut;
  if(ok&&end>start){
   I hi=seg?end*999/1000:m(end,100027*F/100000);
   for(I t=start;t<hi;t+=group){
    I b=min(t+group,hi);
    I x=m(b,100027*F/100000);
    I g=m(d(b,t),F+F/1000000)-F;
    if(!seg)update(x,g,F);
    else{
     sw.batch(x,g);
     I rr=vr;
     vr=m(rr,d(start,b));
     bool keep=test(x);
     vr=rr;
     if(!keep)break;
    }
   }
  }
  if(!seg)test(z);
 }
 assert(best<cap);
 I D=0,E=0,B=R+694*F/1000;
 for(auto q:tab.sums){
  if(q.top<z)continue;
  if(q.v>=y+w)break;
  I t=q.top;
  assert(ord.U(t)<cap);D+=m(q.b,m(F-ramp(q.v,y,w),F+ord.U(t)));
 }
 if(y+w>cut){
  I ma=F+ord.U(y+w+h);assert(ma<=cap);
  for(I i=max(z,cut);i<y+w;i+=h)D+=m(d(h,i),m(F-ramp(i,y,w),F+ord.U(i+h)));
  D+=m(55*F/100000,ma);
 }
 // extra square loss per q
 for(auto p:primes){
  if(p.l<z)continue;
  if(p.p>50000)break;
  I q=p.p;
  I a=ord.U(2*p.u)==cap?cap:up(F+ord.U(2*p.u),q*(q-1));
  I c=F;
  for(int j=0,r=1;j<=6 && primes[max(j-1,0)].u<z;j++,r*=3){
   if(j)c=fit(up(W(c)*(primes[j-1].p-1),primes[j-1].p));
   I v=up(d(c,V),2*q*q)+d(m(15*F/10*r,negexp(L)),V);
   a=min(a,m(B,v));
   if(j<6){
    int l=primes[j].p;c=up(c*(l-2),l-1);
   }
  }
  E+=(p.u<=y?1:2)*a;
 }
 if(z<cut){
  I tail=0;
  for(auto p:primes)if(p.p>50000&&p.u<cut&&p.u>=z)tail+=up(F,I(p.p)*p.p);
  I v=d(3*B,V); if(ord.U(28*F)<cap)v=min(v,m(20001*F/10000,F+ord.U(28*F)));
  E+=m(v,tail);
 }
 E+=d(m(3*B,m(16*F/100,negexp(max(z,cut)))),V);
 I S=F-ord.b[0];
 I loss=d(m(10*B,negexp(L/2)),V);
 I gap=S-up(D,2)-up(E,2)-best-loss;
 if(show)printf("1000L_floor=%lld z=%lld sw=%lld S D E T switched loss gap (1e-12) %lld %lld %lld %lld %lld %lld %lld\n",L/1000000000,z,where,S,up(D,2),up(E,2),T,best,loss,gap);
 return {L,z,S,D,E,T,best,loss,gap,Z};
}
int main(int argc,char**argv){
 assert(argc==3);
 init(1203000);
 I worst=F,at=0;
 int count=0;
 for(I l=atoi(argv[1])*F;l<atoi(argv[2])*F;){
  I inc=(l<76*F?F/16:l<110*F?F/8:l<190*F?F/4:l<210*F?F/8:l<240*F?F/4:F/2);
  Table tab(l<110*F?F/128:l<220*F?F/64:F/32);
  I base=l<70*F?0:l*98/1000;
  int Z=0;
  int small[]={23,23,29,31,37,41,47,37,41,43,47,53,59,71,71,79,89,97,107,127,127,151,163,179,191,211,223,241,277,311,331,367,397,443,467,521,577,641,709,787,863,947};
  if(!base)Z=small[l/F-29];
  Result a=trial(l,l+inc,Z,F/2,dl(2*F,l),tab,true,base);
  assert(a.gap>0);
  if(a.gap<worst)worst=a.gap,at=l;
  l+=inc;
  ++count;
  fflush(stdout);
 }
 printf("blocks=%d worst=%lld at=%lld (1e12 units)\n",count,worst,at);
}
