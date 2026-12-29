#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
int pc(int x){return __builtin_popcount(x);}
struct Set{
 W a[16]={};
 void add(int j){a[j/64]|=W(1)<<(j%64);}
 void del(int j){a[j/64]&=~(W(1)<<(j%64));}
 bool has(int j)const{return a[j/64]>>(j%64)&1;}
 void merge(const Set& t){for(int h=0;h<16;h++)a[h]|=t.a[h];}
 void keep(const Set& t){for(int h=0;h<16;h++)a[h]&=t.a[h];}
 int size()const{int n=0;for(W b:a)n+=__builtin_popcountll(b);return n;}
 bool empty()const{W x=0;for(W b:a)x|=b;return x==0;}
};
const int L=358;
struct Rows{
 W w[L]; int begin,end;
 W at(int h){return w[h];}
};
Set row[22880],normal;
W covers[1024][L];
int target[1024],perm[1024],rev[1024],runs[1024];
int ext[8],n2=0,two[18],nx=0;
Rows all;
void init(){
 for(int j=0;j<1024;j++){
  for(int i=0;i<10;i++)rev[j]=rev[j]*2+((j>>i)&1);
  runs[j]=1+pc((j^(j>>1))&511);
  if(runs[j]==2)two[n2++]=j;
  target[j]=j;
 }
 sort(target,target+1024,[](int a,int b){
  return make_pair(runs[a],abs(pc(a)-5))<make_pair(runs[b],abs(pc(b)-5));
 });
 for(int i=0;i<1024;i++){perm[target[i]]=i;if(runs[target[i]]>=3)normal.add(i);}
 int hist[17]={},priv[16]={};
 int given[]={0,3,62,204,255,390,425,496,527,598,633,768,819,961,1020,1023};
 vector<array<int,10>> positions;
 for(int s=0;s<32768;s++)if(pc(s)==10){
  array<int,10> pos;int n=0;
  for(int k=0;k<15;k++)if((s>>k)&1)pos[n++]=k;
  positions.push_back(pos);
 }
 vector<pair<int,int>> order;
 int nr=0;
 long long hits=0;
 for(int x=0;x<32768;x++){
  Set sub;
  for(auto& pos:positions){
   int j=0;for(int k=9;k>=0;k--)j=2*j+((x>>pos[k])&1);
   sub.add(perm[j]);
  }
  int score=0,last=-1;
  for(int k=0;k<16;k++)if(sub.has(perm[given[k]])){score++;last=k;}
  hist[score]++;if(score==1)priv[last]++;
  if(sub.has(perm[0])||sub.has(perm[1023]))continue;
  int m=0;
  for(int i=0;i<18;i++)if(sub.has(perm[two[i]]))m|=1<<i;
  hits+=sub.size();
  sub.keep(normal);
  if(sub.empty()){assert(nx<8);ext[nx++]=m;}
  order.emplace_back(sub.size(),nr);
  row[nr++]=sub;
 }
 cout<<"positions "<<positions.size()<<" rows "<<nr<<" incidences "<<hits<<" two-run constraints "<<nx<<endl;
 cout<<"multiplicities 0..16";for(int v:hist)cout<<" "<<v;cout<<endl;
 cout<<"private";for(int v:priv)cout<<" "<<v;cout<<endl;
 assert(nx==8&&nr==22880&&n2==18&&!hist[0]);
 sort(order.begin(),order.end());
 // Recover columns for two-run words by testing the end of the first run.
 vector<Set> tmp(row,row+nr);
 vector<int> inputs;
 for(int x=0;x<32768;x++)if(pc(x)>=6&&pc(x)<=9)inputs.push_back(x);
 for(int i=0;i<nr;i++){
  int idx=order[i].second,x=inputs[idx];
  row[i]=tmp[idx];
  W b=W(1)<<(i%64);
  all.w[i/64]|=b;
  for(int j:two){
   int k=0;for(int l=0;l<15&&k<10;l++)if(((x>>l)&1)==((j>>k)&1))k++;
   if(k==10)covers[perm[j]][i/64]|=b;
  }
  for(int j=0;j<1024;j++)if(row[i].has(j))covers[j][i/64]|=b;
 }
 all.begin=0;all.end=L;
}
long long nodes[13],jobs;
int path[13],limit,offset,mod;
void stats(){
 cout<<"seconds "<<double(clock())/CLOCKS_PER_SEC<<" jobs "<<jobs<<" nodes by remaining budget 0..12";
 for(auto v:nodes)cout<<" "<<v;
 cout<<endl;
}
[[noreturn]] void yes(int p){
 cout<<"found";for(int i=p;i<limit;i++)cout<<" "<<target[path[i]];cout<<endl;exit(1);
}
// Return the union of a family of unhit rows requiring more than p words.
// Every branch tries the first available word hitting the first row.
// When it fails, all remaining solutions must hit the returned family
// already with their first word, since the other p-1 do not suffice.
template<int p> Set search(Rows &r,Set avail,int skip){
 nodes[p]++;
 W *hits=covers[skip];
 int h=r.begin;
 while(h<r.end&&!(r.w[h]&~hits[h]))h++;
 if(h==r.end)yes(p);
 if constexpr(p==0)return row[64*h+__builtin_ctzll(r.w[h]&~hits[h])];
 if constexpr(p==1){
   Set conflict;
   for(;h<r.end;h++)for(W bits=r.w[h]&~hits[h];bits;bits&=bits-1){
    auto &s=row[64*h+__builtin_ctzll(bits)];
    avail.keep(s);conflict.merge(s);
    if(avail.empty())return conflict;
   }
   for(int j=0;j<1024;j++)if(avail.has(j)){path[0]=j;yes(0);}
   abort();
 }else if constexpr(p>1){
   Rows rr;
   rr.begin=h;rr.end=r.end;
   for(int t=h;t<r.end;t++)rr.w[t]=r.w[t]&~hits[t];
   Set conflict=row[64*h+__builtin_ctzll(rr.w[h])];
   Set branch=conflict;branch.keep(avail);
   for(int k=0;k<16;k++)while(branch.a[k]){
    int j=k*64+__builtin_ctzll(branch.a[k]);
    path[p-1]=j;
    avail.del(j);
    Set cause=search<p-1>(rr,avail,j);
    conflict.merge(cause);branch.keep(cause);
   }
   return conflict;
 }
}
void run(int p,Rows&r,Set avail,int skip){
 switch(p){
#define CASE(k) case k:search<k>(r,avail,skip);break;
 CASE(0) CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8) CASE(9) CASE(10)
 default:abort();
 }
}
int main(int argc,char**argv){
 assert(argc==4);
 limit=atoi(argv[1])-2;offset=atoi(argv[2]);mod=atoi(argv[3]);assert(limit<=12&&limit>=2&&offset>=0&&offset<mod);
 init();
 int c[18],r[18];
 for(int k=0;k<18;k++){
  c[k]=find(two,two+18,1023-two[k])-two;
  r[k]=find(two,two+18,rev[two[k]])-two;
 }
 int total=0;
 for(int d=2;d<=limit;d++){
  int count=0;
  for(int m=0;m<262144;m++){
   if(pc(m)!=d||any_of(ext,ext+8,[&](int e){return !(e&m);}))continue;
   int a=0,b=0,z=0;
   for(int i=0;i<18;i++)if((m>>i)&1){a|=1<<c[i];b|=1<<r[i];z|=1<<r[c[i]];}
   if(m>min({a,b,z}))continue;
   count++;
   Rows t=all;
   int k=limit;
   for(int i=0;i<18;i++)if((m>>i)&1){
    int j=perm[two[i]];path[--k]=j;
    for(int h=0;h<L;h++)t.w[h]&=~covers[j][h];
   }
   if(total++%mod==offset){
    jobs++;
    run(k,t,normal,perm[0]);
   }
  }
  cout<<"two-run size "<<d<<" orbits "<<count<<" ";stats();
 }
 cout<<"excluded <= "<<limit+2<<" part "<<offset<<"/"<<mod<<endl;
}
