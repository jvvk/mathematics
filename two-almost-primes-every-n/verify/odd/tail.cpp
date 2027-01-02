#ifdef NDEBUG
#error "assertions are part of the proof: build without -DNDEBUG"
#endif
#include "fixed.h"
constexpr I cap=100*F;
I h=F/20000;
struct Sieve{
 int n=F/2/h;
 I M;
 vector<I> u,b,e;
 Sieve(I target,I X,I Y,I lcost,bool inf):M(target),u(n+1),b(n+1),e(n+1){
  for(int i=0;i<=n;i++){
   I x=i*h;
   I r=lcost-ml(F/2-x,X);
   if(!inf)e[i]=r>=4*F?cap:ex(r);
   else e[i]=x<=lcost?1:cap;
   u[i]=e[i];b[i]=min(M,e[i]);
  }
  (void)Y;
  mono();
 }
 void batch(I logp,I g,int head=0){
  int s=up(logp,h);assert(s>=1);
  for(int i=n;i>=0;i--){
   u[i]=min(cap,u[i]+m(g,u[i]+(i+s<=n?b[i+s]:M)));
   b[i]=i+s>n||u[i+s]==cap?M:min(M,b[i]+m(g,b[i]+u[i+s]));
   if(head){
    I a=e[i]<<head;
    u[i]=min(u[i],a);b[i]=min(b[i],a);
   }
  }
  mono();
 }
 I U(I x){I a=u[up(x,h)];assert(a<cap);return a;}
 void mono()const{for(int i=0;i<n;i++)assert(u[i]<=u[i+1]&&b[i]<=b[i+1]);}
};
I run(I X,I Y,I z,bool inf=false){
 I y=up(F-z,3),w=d(F/2,X);
 I B=F+d(694*F/1000,X);
 I D=0,T=0;
 I step=F/50000;
 auto f=[&](I v)->I{
   I x=F-v;
   if(x<=2*y-2)return 0;
   I t=d(lnup(x-y+1,y-1),2*x);
   return v<y+w?t:up(2*t,3);
 };
 for(I v=z;v<F-2*y+2;v+=step)T+=m(d(step,v),f(v));
 T=m(B,T+m(f(z),26*F/100000))+F/100000;
 I co=lnup(25*Y/10);
 I cs=lnup(10*F)+2*lnup(Y)+m(245*F/10000,X);
 if(inf)co=491*F/1000,cs=440*F/1000;
 Sieve ord(F,X,Y,co,inf),sw(T,X,Y,cs,inf);
 auto both=[&](I x,I g,int head=0){ord.batch(x,g,head);sw.batch(x,g,head);};
 if(!inf){
  int j=0;
  for(int i=0;primes[i].u<14*F;){
   auto p=primes[i];++j;
   if(j<=14){
    both(d(p.u,X),up(F,p.p-2),j);
    ++i;
   }else{
    I x=p.u+F/32,g=F;
    while(primes[i].u<=x&&primes[i].u<14*F){
     int q=primes[i++].p;
     g=up(W(g)*(q-1),q-2);
    }
    both(d(x,X),g-F);
   }
  }
 }
 I eta=100027*F/100000;
 I start=inf?F/5000:dl(14*F,Y);
 I t=dl(start,eta);
 while(t<z){
  I v=min(z,t+min(2*h,t/16));
  both(m(v,eta),m(d(v,t),F+F/1000000)-F);
  t=v;
 }
 I best=T+sw.u[0],where=z;
 for(t=z;t<18*F/100;){
  I v=t+min(2*h,t/16);
  sw.batch(m(v,eta),m(d(v,t),F+F/1000000)-F);
  I s=T+sw.u[0];
  if(s>F/2)break;
  I charge=m(d(z,v),s);
  if(charge<best)best=charge,where=v;
  t=v;
 }
 for(I v=z;v<y+w;v+=h)D+=m(m(d(h,v),F-min(F,max(I(0),dl(v-y,w)))),F+ord.U(v+h));
 D+=m(55*F/100000,F+ord.U(y+w+h));
 I gap=F-ord.b[0]-up(D,2)-best-F/5000;
 printf("%lld %lld z%lld sw%lld S D T net (ppm) %lld %lld %lld %lld\n",X/F,Y/F,z*1000/F,where*10000/F,(F-ord.b[0])/1000000,D/2000000,best/1000000,gap/1000000);return gap;
}
int main(){
 init(1203000);
 I worst=F;
 int count=0;
 for(int a=400;a<80000;){
   int b=min(80000,a+a/(a<=500?50:a<=800?25:a<=2000?12:5));
   I res=run(a*F,b*F,98*F/1000);
   assert(res>0);
   worst=min(worst,res);
   ++count;
   a=b;
   fflush(stdout);
 }
 I r=run(80000*F,80000*F,98*F/1000,true);
 assert(r>0);
 printf("finite blocks=%d worst=%lld infinite=%lld (1e-12)\n",count,worst,r);
}
