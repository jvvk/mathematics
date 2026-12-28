// Lists every connected poset on n points with e(P) >= T, up to isomorphism, and reports the largest f = e/#Aut.
// Seeds: all orientations of all free trees on n vertices (gentreeg -p on stdin gives parent lists) with e >= T.
// Step: add one comparable pair x<y keeping transitivity; keep if e >= T; canonical form by nauty.
// usage: gentreeg -p -q n | grow n T [threads] > out   (out: e aut closure-hex for every poset with e/aut >= T/ KEEP)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <unordered_set>
#include <thread>
#include <atomic>
#include <algorithm>
#include <map>
#define NN 16
extern "C" {
#include <nauty/nauty.h>
#include <nauty/nautinv.h>
}
using namespace std;
typedef unsigned long long u64;
typedef array<uint16_t,NN> P;   // down[v]: strict down-set (transitively closed)
struct H{size_t operator()(const P&p)const{u64 h=1469598103934665603ULL;for(auto x:p){h^=x;h*=1099511628211ULL;h^=h>>29;}return h;}};
int n; u64 T;
u64 ext(const P&d){                       // DP over down-sets
  static thread_local vector<u64> dp; dp.assign(1u<<n,0); dp[0]=1; unsigned F=(1u<<n)-1;
  for(unsigned S=0;S<F;S++){u64 c=dp[S]; if(!c)continue;
    for(unsigned r=F&~S;r;r&=r-1){int v=__builtin_ctz(r); if(!(d[v]&~S)) dp[S|1u<<v]+=c;}}
  return dp[F];
}
P canon(const P&d,u64&aut){
  static DEFAULTOPTIONS_DIGRAPH(o); o.getcanon=TRUE; statsblk st; graph g[NN],c[NN]; int lab[NN],ptn[NN],orb[NN];
  for(int i=0;i<n;i++)g[i]=0;
  for(int v=0;v<n;v++)for(int u=0;u<n;u++)if(d[v]>>u&1)ADDELEMENT(&g[v],u);
  densenauty(g,lab,ptn,orb,&o,&st,1,n,c);
  P q{}; for(int v=0;v<n;v++)for(int u=0;u<n;u++)if(ISELEMENT(&c[v],u))q[v]|=1<<u;
  double a=st.grpsize1; for(int i=0;i<st.grpsize2;i++)a*=10; aut=(u64)(a+0.5); return q;
}
template<class F> void par(size_t N,int th,F f){atomic<size_t> nx(0);vector<thread> v;
  for(int t=0;t<th;t++)v.emplace_back([&,t]{size_t i;while((i=nx.fetch_add(64))<N)for(size_t j=i;j<min(N,i+64);j++)f(j,t);});for(auto&x:v)x.join();}
int main(int c,char**a){
  n=atoi(a[1]);T=strtoull(a[2],0,10);int th=c>3?atoi(a[3]):6; nauty_check(WORDSIZE,1,n,NAUTYVERSIONID);
  vector<vector<int>> trees; int x; for(;;){vector<int> p(n);bool ok=true;for(int i=0;i<n;i++)if(scanf("%d",&x)!=1){ok=false;break;}else p[i]=x-1;if(!ok)break;trees.push_back(p);}
  size_t M=trees.size()<<(n-1); vector<vector<P>> loc(th);
  par(M,th,[&](size_t j,int t){const auto&p=trees[j>>(n-1)];unsigned o=j&((1u<<(n-1))-1);P d{};
    // child i (>=1), parent p[i]; bit set: child < parent
    for(int i=1;i<n;i++){if(o>>(i-1)&1)d[p[i]]|=1<<i;else d[i]|=1<<p[i];}
    for(int k=0;k<n;k++)for(int v=0;v<n;v++)if(d[v]>>k&1)d[v]|=d[k];
    if(ext(d)>=T)loc[t].push_back(d);});
  unordered_set<P,H> seen; vector<P> fr; map<u64,vector<pair<u64,P>>,greater<u64>> top; u64 A;
  auto add=[&](const P&d,vector<P>&o){P q=canon(d,A);if(seen.insert(q).second){o.push_back(q);u64 e=ext(q);if(e%A){fprintf(stderr,"NONINTEGRAL\n");exit(3);}
     top[e/A].push_back({A,q});if(top.size()>40)top.erase(prev(top.end()));}};
  size_t raw=0;for(auto&l:loc){raw+=l.size();for(auto&d:l)add(d,fr);l.clear();}
  fprintf(stderr,"n=%d T=%llu trees=%zu oriented kept %zu, classes %zu\n",n,T,trees.size(),raw,fr.size());
  while(fr.size()){vector<P> nw;
    for(size_t b=0;b<fr.size();b+=200000){size_t N=min(fr.size()-b,(size_t)200000);
      par(N,th,[&](size_t j,int t){const P&d=fr[b+j];
        for(int x=0;x<n;x++)for(int y=0;y<n;y++){if(x==y||d[y]>>x&1||d[x]>>y&1||(d[x]&~d[y]))continue;
          bool ok=true;for(int z=0;z<n&&ok;z++)if(d[z]>>y&1&&!(d[z]>>x&1))ok=false; if(!ok)continue;
          P q=d;q[y]|=1<<x;if(ext(q)>=T)loc[t].push_back(q);}});
      for(auto&l:loc){for(auto&d:l)add(d,nw);l.clear();}}
    fprintf(stderr,"level: %zu new, %zu total\n",nw.size(),seen.size());fr.swap(nw);if(seen.size()>60000000){fprintf(stderr,"TOO BIG\n");return 2;}}
  printf("TOTAL %zu\n",seen.size());
  for(auto&k:top)for(auto&r:k.second){printf("%d %llu %llu f=%llu",n,k.first*r.first,r.first,k.first);for(int v=0;v<n;v++)printf(" %x",r.second[v]);puts("");}
}
