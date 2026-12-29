// Standalone binary subsequence covering lower bound for (n,m)=(15,10).
#include <algorithm>
#include <array>
#include <fstream>
#include <unistd.h>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <random>
using namespace std;
ofstream logfile;
int part,parts;
uint64_t jobs;

using U=uint64_t;
constexpr int M=10,N=15,X=1<<N,Y=1<<M,MAXR=22880;
using V = U __attribute__((vector_size(16)));
struct B {
 V v[8]{};
 bool operator[](int i) const{return (v[i/128][i/64%2]>>(i%64))&1;}
 void set(int i){v[i/128][i/64%2]|=U(1)<<(i%64);}
 void set(){for(auto &a:v)a=V{~U(0),~U(0)};}
 void reset(int i){v[i/128][i/64%2]&=~(U(1)<<(i%64));}
 B& operator&=(const B &b){for(int i=0;i<8;i++)v[i]&=b.v[i];return *this;}
 B& operator|=(const B &b){for(int i=0;i<8;i++)v[i]|=b.v[i];return *this;}
 B operator&(const B &b)const{B t=*this;t&=b;return t;}
 int count()const{int t=0;for(auto a:v)t+=__builtin_popcountll(a[0])+__builtin_popcountll(a[1]);return t;}
 bool none()const{V c{0,0};for(auto a:v)c|=a;return !(c[0]|c[1]);}
};
using R=array<U,(MAXR+63)/64>;
R start,miss[Y];
B mask[MAXR];
vector<int> listcol[MAXR];
int selected[20],budget,seconds_limit;
U calls[20],counted;
auto t0=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
void report(int d){
 ostream &out=logfile;
 out<<"time "<<elapsed()<<" nodes "<<counted<<" by depth";
 for(int i=1;i<=budget;i++)out<<" "<<calls[i];
 out<<" path";for(int i=0;i<d;i++)out<<" "<<selected[i];out<<endl;
 if(d==0 || counted%20000000==0) cout<<"part "<<part<<" time "<<elapsed()<<" nodes "<<counted<<" jobs reached "<<jobs<<endl;
}
void found(int d){
 report(d);
 logfile<<"POSSIBLE COVER"<<endl;
 cout<<"POSSIBLE COVER"<<endl;
 exit(1);
}
// Rows are ordered by approximate size with a little deterministic jitter.
int nw;
void init(){
 vector<pair<int,int>> order;
 mt19937 rnd(42);
 for(int x=0;x<X;x++){
  int wt=__builtin_popcount(x);
  if(wt<6 || wt>9)continue;
  // Generate subsequences by DP on prefixes. Bit j of layer h denotes
  // that the h-bit string j has been obtained.
  B layer[M+1]; layer[0].set(0);
  for(int i=N-1;i>=0;i--){
   int b=(x>>i)&1;
   for(int h=min(N-i,M);h>0;h--){
    for(int j=0;j<(1<<(h-1));j++)if(layer[h-1][j])layer[h].set(j*2+b);
   }
  }
  int l=order.size();
  mask[l]=layer[M];
  int sz=mask[l].count();
  order.emplace_back(sz*(100+(rnd()%18)),l);
 }
 assert(order.size()==MAXR);
 sort(order.begin(),order.end());
 vector<B> copy_mask(mask,mask+MAXR);
 for(auto &r:miss)r.fill(~U(0));
 for(int i=0;i<MAXR;i++){
  mask[i]=copy_mask[order[i].second];
  U bit=U(1)<<(i%64);
  start[i/64]|=bit;
  for(int j=1;j<Y-1;j++)if(mask[i][j]){
   listcol[i].push_back(j);miss[j][i/64]^=bit;
  }
  assert(mask[i].count()==listcol[i].size());
  auto key=[](int j){return 10*__builtin_popcount((j^(j>>1))&511)+abs(5-__builtin_popcount(j));};
  stable_sort(listcol[i].begin(),listcol[i].end(),[&](int a,int b){return key(a)<key(b);});
 }
 nw=start.size();
}
inline int indexof(int h,U w){return h*64+__builtin_ctzll(w);}
// Having picked skip, try two further words. When a proposed first
// word j fails, used is the union of the domains of rows that defeated
// the last word. Every feasible first word hits at least one of them.
// seen collects a witness for the failure of the entire two-word test.
// Therefore any later replacement for skip must hit this witness.
// Word a must cover the first remaining row, word b is unrestricted.
void pairtest(int d,B avail,const R &rem,int h0,int skip,B &pool){
 while(h0<nw && !(rem[h0]&miss[skip][h0]))h0++;
 if(h0==nw)found(d);
 int i0=indexof(h0,rem[h0]&miss[skip][h0]);
 B a=mask[i0]&avail,seen=mask[i0];
 for(int k=0;k<16;k++)while(U z=a.v[k/2][k%2]){
   int j=k*64+__builtin_ctzll(z);
   B t=avail,used;
   for(int h=h0;h<nw;h++)for(U w=rem[h]&miss[j][h]&miss[skip][h];w;w&=w-1){
     auto &r=mask[indexof(h,w)];used|=r;t&=r;
     if(t.none()){seen|=used;a&=used;goto nextj;}
   }
   selected[d]=j;
   for(int v=1;v<Y-1;v++)if(t[v]){selected[d+1]=v;found(d+2);}
   abort();
   nextj:;
 }
 pool&=seen;
}

void solve(int d,B avail,const R &rem,int h0){
 if(d==6 && (jobs++ % parts)!=part)return;
 calls[d]++;
 if(++counted%100000==0){
   if(counted%10000000==0)report(d);
   if(elapsed()>seconds_limit){report(d);cout<<"TIMEOUT"<<endl;exit(2);}
 }
 while(h0<nw && !rem[h0])h0++;
 if(h0==nw)found(d);
 int p=budget-d; if(p==0)return;

 B used,branch;
 int pivot=-1,best=Y+1,packed=0;
 // Find a small uncovered clause and greedily collect disjoint domains.
 // A row intersecting a full packing must use a word in the packing.
 int scanned=0;
 for(int h=h0;h<nw && scanned<(p==3?10:40);h++)for(U w=rem[h];w;w&=w-1){
   int i=indexof(h,w);
   B options=mask[i]&avail;
   if(packed==p)options&=used;
   int a=options.count();
   if(a<best){
      if(!a)return;
      best=a;branch=options;pivot=i;
   }
   if(packed<p && (options&used).none()){
     used|=options;
     if(++packed==p){
       branch&=used;best=branch.count();
       if(best==0)return;
     }
   }
   scanned++;
 }
 if(packed==p)avail=used;
  R sub;
 if(p==3){
   for(int k=0;k<16;k++)while(U z=branch.v[k/2][k%2]){
     int j=k*64+__builtin_ctzll(z);
     selected[d]=j;avail.reset(j);
     pairtest(d+1,avail,rem,h0,j,branch);
   }
   return;
 }
 for(int j:listcol[pivot])if(branch[j]){
   selected[d]=j;
   avail.reset(j);

   for(int h=h0;h<nw;h++)sub[h]=rem[h]&miss[j][h];
   solve(d+1,avail,sub,h0);
 }
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 part=atoi(argv[3]);parts=atoi(argv[4]);
 assert(0<=part && part<parts);
 logfile.open(argv[5]);logfile.exceptions(ios::failbit|ios::badbit);
 budget=atoi(argv[1])-2;seconds_limit=atoi(argv[2]);assert(budget>=3 && budget<=14);
 alarm(seconds_limit+10);
 logfile<<"total bound "<<budget+2<<" part "<<part<<" of "<<parts<<endl;
 init();cout<<"rows "<<MAXR<<" budget after constants "<<budget<<endl;
 B allowed;allowed.set();allowed.reset(0);allowed.reset(Y-1);

 vector<int> cols;
 for(int t=1;t<10;t++){
   int j=(1<<t)-1;cols.push_back(j);cols.push_back(1023-j);allowed.reset(j);allowed.reset(1023-j);
 }
 // Two orientations at each split size. For 0...01...1 to cover all four
 // inputs of this orientation, some chosen 1-run has length <=6, some >=4.
 for(int len=2;len<=budget;len++){
  int n=0;
  for(int m=0;m<(1<<18);m++)if(__builtin_popcount(m)==len){
   if(!(m&0x555) || !(m&0xaaa) || !(m&0x15540) || !(m&0x2aa80)) continue;
   int c=0,r=0,b=0;
   for(int i=0;i<18;i++)if((m>>i)&1){
      c|=1<<(i^1);
      r|=1<<(17-i);
      b|=1<<((17-i)^1);
   }
   if(min({r,c,b})<m)continue;
   R rem=start;
   int d=0;
   for(int i=0;i<18;i++)if((m>>i)&1){
     int j=cols[i];selected[d++]=j;
     for(int h=0;h<nw;h++)rem[h]&=miss[j][h];
   }
   n++;
   solve(d,allowed,rem,0);
  }
  report(0);
  logfile<<"done "<<len<<" count "<<n<<" reached "<<jobs<<endl;
  cout<<"done "<<len<<" count "<<n<<endl;
 }
 logfile<<"EXCLUDED size <= "<<budget+2<<" part "<<part<<" of "<<parts<<" jobs "<<jobs<<endl;
 cout<<"EXCLUDED size <= "<<budget+2<<" part "<<part<<" of "<<parts<<" jobs "<<jobs<<endl;
}
