#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
#include <cstdlib>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr I F=1000000000000LL;
I fit(W v){ assert(v>=-INT64_MAX && v<=INT64_MAX); return (I)v;}
I up(W x,I y){assert(y>0);return fit((x+(x>0?y-1:0))/y);}
I down(W x,I y){return -up(-x,y);}
I m(I x,I y){return up(W(x)*y,F);}
I d(I x,I y){return up(W(x)*F,y);}
I ml(I x,I y){return -m(-x,y);}
I dl(I x,I y){return -d(-x,y);}
I sq(I x){return m(x,x);}
I cb(I x){assert(x>=0);return m(x,sq(x));}
I lnr(I x,I y=F){ // lower log(x/y)
 assert(x>0&&y>0);
 int k=0;
 while(x<y)x*=2,k--;
 while(x>=2*y)y*=2,k++;
 I t=dl(x-y,x+y),v=t,s=k*693147180559LL+min(0,k);
 for(int j=1;j<=25;j+=2){s+=2*v/j;v=ml(v,ml(t,t));}
 return s;
}
I lnup(I x,I y=F){return -lnr(y,x);}
I negexp(I x){ // upper exp(-x), x>=0
 assert(x>=0); if(x>=28*F)return 1;
 I a=F;
 for(int j=20;j>0;--j)a=F+ml(a,x/32)/j;
 a=d(F,a);
 for(int j=0;j<5;++j)a=sq(a);
 return a;
}
I ex(I x){ // upper exp(x) up to 14, or negative
 if(x<=0)return negexp(-x);
 assert(x<=14*F);
 I a=2*F;
 for(int j=20;j>0;--j)a=F+up(m(a,up(x,16)),j);
 for(int j=0;j<4;++j)a=sq(a);
 return a;
}
struct Prime {int p; I l,u;};
vector<Prime> primes;
void init(int n){
 vector<bool> mark(n+1);
 for(int p=2;p<=n;p++)if(!mark[p]){
  if(p>2){I l=lnr(p,1);primes.push_back({p,l,l+100});}
  for(I j=I(p)*p;j<=n;j+=p)mark[j]=true;
 }
}
