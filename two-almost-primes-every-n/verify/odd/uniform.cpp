#ifdef NDEBUG
#error "assertions are part of the proof: build without -DNDEBUG"
#endif
// Standalone certificate for 200001 <= N <= 8000000000001, N odd.
// The two lanes encode N=4i+1,4i+3. A source bit j means m=2j+1.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using namespace std;
using I=int64_t;
using U=uint64_t;
constexpr int W=16384, P=64, L=64*W, limit=16000;
bool marked[limit+1];
vector<int> primes, lane[2];
struct Mask {
 int len=1;
 vector<U> bits;
 Mask(initializer_list<int> factors){
   for(int p:factors)len*=p;
   bits.resize(len,~U(0));
   for(int p:factors)for(int j=p/2;j<64*len;j+=p)bits[j>>6]&=~(U(1)<<(j&63));
 }
 void apply(U* a,I b)const{
   int k=(b/64)%len;
   for(int i=0;i<W;){
     int h=min(W-i,len-k);
     for(int j=0;j<h;j++)a[i+j]&=bits[k+j];
     i+=h;k=0;
   }
 }
};
const Mask masks[]={{3,5,7,11,13},{17,19,23},{29,31},{37,41},{43,47},{53,59},{61,67},{71,73},{79,83},{89,97}};
struct Result{I count=0,at=0;int high=0;};
void check(I lo,I hi,Result* r){
 vector<U> mem(P+W);
 U *a=mem.data()+P;
 vector<int> shifts;
 I base=(lo/64-P)*64;
 assert(base>0);
 for(int p:primes)if(p>97)shifts.push_back((p/2+p-base%p)%p);
 int off=upper_bound(primes.begin(),primes.end(),97)-primes.begin();
 I t=0;
 while(2*t*(t+1)<base)++t;
 for(I b=base;b<=hi;b+=L){
   fill(a,a+W,~U(0));
   for(auto& m:masks)m.apply(a,b);
   for(int j=0;j<(int)shifts.size();j++){
     int k=shifts[j],p=primes[off+j];
     for(;k<L;k+=p)a[k>>6]&=~(U(1)<<(k&63));
     shifts[j]=k-L;
   }
   while(2*t*(t+1)<b+L){
     I k=2*t*(t+1)-b;
     assert(k>=0);a[k>>6]&=~(U(1)<<(k&63));++t;
   }
   for(int k=0;k<W;k++){
     I i=b+64*k;
     if(i+63<lo||i>hi)continue;
     U mask=~U(0);
     if(i<lo)mask&=~U(0)<<(lo-i);
     if(i+63>hi)mask&=~U(0)>>(i+63-hi);
     for(int h=0;h<2;h++){
       U missing=mask;
       if(h==1&&i+63>=2000000000000LL&&hi==2000000000000LL)
         missing &= ~(U(1)<<(hi-i));
       r->count+=__builtin_popcountll(missing);
       if(!missing)continue;
       for(int p:lane[h]){
         int shift=(p+1)/4;
         assert(shift<64*P);
         int j=k-(shift>>6),s=shift&63;
         U last=missing;
         U good=a[j]<<s;
         if(s)good|=a[j-1]>>(64-s);
         missing&=~good;
         if(!missing){
           if(p>r->high){r->high=p;r->at=4*(i+__builtin_ctzll(last))+1+2*h;}
           break;
         }
       }
       assert(!missing);
     }
   }
   copy(a+W-P,a+W,a-P);
 }
}
int main(int argc,char**argv){
 assert(argc==3);
 for(int p=2;p<=limit;p++)if(!marked[p]){
   if(p>2){primes.push_back(p);lane[p%4==1].push_back(p);}
   for(I i=I(p)*p;i<=limit;i+=p)marked[i]=true;
 }
 for(int block=atoi(argv[1]);block<atoi(argv[2]);block++){
   constexpr I step=250000000000LL;
   I lo=block?step*block:50000,hi=step*(block+1)-(block==7?0:1);
   assert(block>=0&&block<8&&2*hi+1<I(limit)*limit*limit);
   constexpr int T=8;
   thread jobs[T];Result res[T],out;
   for(int j=0;j<T;j++)jobs[j]=thread(check,lo+(hi-lo+1)*j/T,lo+(hi-lo+1)*(j+1)/T-1,res+j);
   for(int j=0;j<T;j++){
     jobs[j].join();
     out.count+=res[j].count;
     if(res[j].high>out.high){out.high=res[j].high;out.at=res[j].at;}
   }
   I last=4*hi+(block==7?1:3);
   assert(out.count==(last-(4*lo+1))/2+1);
   printf("%lld..%lld count=%lld max_p=%d at=%lld\n",(long long)lo*4+1,(long long)last,(long long)out.count,out.high,(long long)out.at);
   fflush(stdout);
 }
}
