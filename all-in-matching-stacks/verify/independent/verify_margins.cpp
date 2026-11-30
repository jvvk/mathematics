#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long; using A=array<int,3>; using S=array<A,3>;
struct P{I x,z,w;};
struct Key{S s;int n; bool operator==(Key const&o)const{return n==o.n&&s==o.s;}};
struct Hash{size_t operator()(Key const&k)const{size_t h=k.n;for(auto a:k.s)for(int v:a)h=(h^(uint32_t)v)*1099511628211ULL;return h;}};
I pw[14];
struct Eval{
 vector<P> vs; bool upper; unordered_map<Key,I,Hash> memo; uint64_t calls=0,unknown=0;
 int signs(A a){bool pos=false,neg=false,zero=true;for(auto p:vs){__int128 v=(__int128)a[0]*p.x+(__int128)a[1]*p.w+(__int128)a[2]*p.z;pos|=v>0;neg|=v<0;zero&=v==0;} if(zero)return 2;if(!neg)return 4;if(!pos)return 1;return 7;}
 I run(S s,int n){if(!n)return upper?2:0; if(s[2]<s[1])swap(s[1],s[2]);Key k{s,n};auto it=memo.find(k);if(it!=memo.end())return it->second;++calls;I answer=0;
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
  A diff;for(int t=0;t<3;t++)diff[t]=s[i][t]-s[j][t];int mask=signs(diff);if(mask==7)++unknown;I val=upper?0:INT64_MAX;
  for(int bit=1;bit<=4;bit*=2)if(mask&bit){I q;
   if(bit==2)q=(i==0||j==0)?3*pw[n-1]:0;
   else{int poor=bit==1?i:j,rich=bit==1?j:i;S nxt=s;for(int t=0;t<3;t++){nxt[poor][t]=2*s[poor][t];nxt[rich][t]=s[rich][t]-s[poor][t];}q=(poor==0?3*pw[n-1]:0)+run(nxt,n-1);}
   val=upper?max(val,q):min(val,q);
  }answer+=val;
 }memo.emplace(k,answer);return answer;}
};
pair<I,I> rat(string s){auto p=s.find('/');if(p==string::npos)return{stoll(s),1};return{stoll(s.substr(0,p)),stoll(s.substr(p+1))};}
string rational(I a,I b){I g=gcd(a,b);return to_string(a/g)+"/"+to_string(b/g);}
int main(int argc,char**argv){auto start=chrono::steady_clock::now();pw[0]=1;for(int i=1;i<=13;i++)pw[i]=6*pw[i-1];ifstream in(argc>1?argv[1]:"faces.txt");if(!in){cerr<<"cannot open input\n";return 2;}ofstream out(argc>2?argv[2]:"margins.tsv");string line;size_t row=0,bad=0,less=0,differ=0;I minnum=1,minden=0;size_t minrow=0;uint64_t calls=0,unknown=0;map<array<I,5>,I> baseline;
 while(getline(in,line)){++row;vector<string> f;stringstream ss(line);string q;while(getline(ss,q,';'))f.push_back(q);int n=stoi(f[2]);if(n<0||n>13){cerr<<"unsupported depth\n";return 2;}vector<P> vs;stringstream pp(f[1]);while(pp>>q){auto comma=q.find(',');auto x=rat(q.substr(0,comma)),z=rat(q.substr(comma+1));I w=lcm(x.second,z.second);vs.push_back({x.first*(w/x.second),z.first*(w/z.second),w});}
 Eval lo{vs,false};I l=lo.run(S{A{1,0,0},A{0,1,0},A{0,0,1}},n);calls+=lo.calls;unknown+=lo.unknown;
 auto zcmp=[](P a,P b){return (__int128)a.z*b.w<(__int128)b.z*a.w;};P zlo=*min_element(vs.begin(),vs.end(),zcmp),zhi=*max_element(vs.begin(),vs.end(),zcmp);I g=gcd(zlo.z,zlo.w);zlo.z/=g;zlo.w/=g;g=gcd(zhi.z,zhi.w);zhi.z/=g;zhi.w/=g;array<I,5> bk{zlo.z,zlo.w,zhi.z,zhi.w,n};I u;auto bi=baseline.find(bk);if(bi!=baseline.end())u=bi->second;else{Eval hi{{P{0,zlo.z,zlo.w},P{0,zhi.z,zhi.w}},true};u=hi.run(S{A{0,1,0},A{0,1,0},A{0,0,1}},n);calls+=hi.calls;unknown+=hi.unknown;baseline[bk]=u;}
 I a=l-u,b=3*pw[n];auto claimed=rat(f[3]);if(a<=0){++bad;cout<<"NONPOSITIVE row="<<row<<" margin="<<rational(a,b)<<endl;}if((__int128)a*claimed.second<(__int128)claimed.first*b)++less;if((__int128)a*claimed.second!=(__int128)claimed.first*b){++differ;cout<<"DIFFERS row="<<row<<" margin="<<rational(a,b)<<" logged="<<f[3]<<endl;}if(!minden||(__int128)a*minden<(__int128)minnum*b){minnum=a;minden=b;minrow=row;}
 out<<row<<'\t'<<rational(a,b)<<'\t'<<rational(l,b)<<'\t'<<rational(u,b)<<'\n';if(row%1000==0)cerr<<"rows="<<row<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" min="<<rational(minnum,minden)<<" calls="<<calls<<endl;
 }
 cout<<"MARGINS rows="<<row<<" nonpositive="<<bad<<" below_claimed="<<less<<" differ="<<differ<<" minimum="<<rational(minnum,minden)<<" minimum_row="<<minrow<<" calls="<<calls<<" unknown_comparisons="<<unknown<<" baseline_intervals="<<baseline.size()<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 if(row==0){cout<<"FAIL: empty input"<<endl;return 1;}
 return (bad||less||differ)?1:0;
}
