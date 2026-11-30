#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Form {vector<int>L,R;};
vector<Form> F(1); vector<int> reps={0};
unordered_map<string,int> intern;
unordered_map<uint64_t,bool> order;
bool le(int a,int b){
 if(a==b)return true;
 uint64_t key=((uint64_t)(uint32_t)a<<32)|(uint32_t)b;
 auto it=order.find(key);if(it!=order.end())return it->second;
 bool ans=true;
 for(int x:F[a].L)if(le(b,x)){ans=false;break;}
 if(ans)for(int x:F[b].R)if(le(x,a)){ans=false;break;}
 order[key]=ans;return ans;
}
int mk(vector<int>L,vector<int>R){
 sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
 sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());
 string key;for(int x:L)key.append((char*)&x,4);int sep=-1;key.append((char*)&sep,4);for(int x:R)key.append((char*)&x,4);
 auto it=intern.find(key);if(it!=intern.end())return it->second;
 int g=F.size();F.push_back({L,R});
 for(int h:reps)if(le(g,h)&&le(h,g)){intern[key]=h;return h;}
 intern[key]=g;reps.push_back(g);return g;
}
struct Graph {int n=0,B=0;array<int,9>N={};};
vector<vector<int>> table(6);
map<int,int> minf,minc,mins;
map<int,Graph> repgraph,repconn;
int encode(const Graph&g){int code=0,k=0;for(int v=0;v<g.n;v++)for(int w=0;w<g.n;w++)if(w!=v){if(g.N[v]>>w&1)code|=1<<k;k++;}return code|(g.B<<k);}
Graph induced(const Graph&g,int mask){Graph h;int keep[9];for(int v=0;v<g.n;v++)if(mask>>v&1){keep[h.n]=v;if(g.B>>v&1)h.B|=1<<h.n;h.n++;}for(int i=0;i<h.n;i++)for(int j=0;j<h.n;j++)if(g.N[keep[i]]>>keep[j]&1)h.N[i]|=1<<j;return h;}
int value(const Graph&g){if(g.n<=4)return table[g.n][encode(g)];vector<int>L,R;for(int v=0;v<g.n;v++){auto h=induced(g,((1<<g.n)-1)&~g.N[v]);int x=value(h);((g.B>>v&1)?L:R).push_back(x);}return mk(L,R);}
bool conn(const Graph&g,bool strong=false){if(!g.n)return false;int full=(1<<g.n)-1;for(int start=0;start<(strong?g.n:1);start++){int seen=1<<start;while(1){int nxt=seen;for(int v=0;v<g.n;v++)if(seen>>v&1){nxt|=g.N[v];if(!strong)for(int w=0;w<g.n;w++)if(g.N[w]>>v&1)nxt|=1<<w;}if(nxt==seen)break;seen=nxt;}if(seen!=full)return false;}return true;}
void saveform(ostream&out,int g){out<<g<<" L";for(int x:F[g].L)out<<" "<<x;out<<" R";for(int x:F[g].R)out<<" "<<x;out<<"\n";}
void dumpgraph(ostream&out,const Graph&g){out<<"n="<<g.n<<" B="<<g.B<<" N=";for(int i=0;i<g.n;i++)out<<g.N[i]<<",";}
Graph join(Graph g,const Graph&h){int offset=g.n;for(int v=0;v<h.n;v++)g.N[offset+v]=h.N[v]<<offset;g.B|=h.B<<offset;g.n+=h.n;return g;}
int failures=0;  // added at release: exit nonzero on any failed check
int main(){
 intern[string(4,'\xff')]=0;table[0]={0};minf[0]=0;repgraph[0]=Graph{};
 for(int n=1;n<=5;n++){
  int narcs=n*(n-1),A=1<<narcs; if(n<=4)table[n].resize(A*(1<<n));
  set<int> vals;long long count=0,weak=0,strong=0,zw=0,zs=0;
  for(int bits=0;bits<A;bits++){
   Graph g;g.n=n;int k=0;for(int v=0;v<n;v++){g.N[v]=1<<v;for(int w=0;w<n;w++)if(v!=w){if(bits>>k&1)g.N[v]|=1<<w;k++;}}
   bool c=conn(g),s=conn(g,true);
   for(int colour=0;colour<(n<=4?(1<<n):n+1);colour++){
    g.B=n<=4?colour:(1<<colour)-1;
    int id;
    vector<int>L,R;
    for(int v=0;v<n;v++){Graph h=induced(g,((1<<n)-1)&~g.N[v]);int x=value(h);((g.B>>v&1)?L:R).push_back(x);}
    id=mk(L,R);
    if(n<=4)table[n][bits+(g.B<<narcs)]=id;
    count++;weak+=c;strong+=s;vals.insert(id);
    if(!minf.count(id)){minf[id]=n;repgraph[id]=g;}
    if(c&&!minc.count(id)){minc[id]=n;repconn[id]=g;}
    if(s&&!mins.count(id))mins[id]=n;
    if(id==0){zw+=c;zs+=s;}
   }
  }
  int bad=0;for(auto [g,size]:minf)if(g&&(!minc.count(g)||minc[g]!=size))bad++;failures+=bad;
  cout<<"n="<<n<<" enumerated="<<count<<" weak="<<weak<<" strong="<<strong<<" distinct="<<vals.size()<<" cumulative="<<minf.size()<<" zero_weak="<<zw<<" zero_strong="<<zs<<" nonzero_fc_discrepancies="<<bad<<" forms="<<F.size()<<endl;
 }
 // Every disconnected six-vertex value has a partition of its components into sizes 1+5,2+4,or3+3.
 // Enumerate sums of all classes with minimum order at most these sizes. A representative suffices for values.
 map<int,Graph> candidates;
 vector<pair<int,Graph>> r(repgraph.begin(),repgraph.end());
 long long sum_pairs=0;
 for(auto [a,g]:r)for(auto [b,h]:r)if(g.n&&h.n&&g.n+h.n<=6){sum_pairs++;auto z=join(g,h);int id=value(z);if(id&&!minc.count(id)&&!candidates.count(id))candidates[id]=z;}
 cout<<"six_vertex_disconnected_sum_pairs="<<sum_pairs<<" new_nonzero_candidates="<<candidates.size()<<endl;
 map<int,Graph> unresolved=candidates;long long checks=0;
 for(auto [target,z]:candidates){
  bool found=false;
  vector<pair<int,int>> cross;
  for(int u=0;u<z.n;u++)for(int v=0;v<z.n;v++)if(u!=v){ // Only arcs crossing original weak components.
   Graph test=z;test.N[u]|=1<<v;
   // Compute original component membership for u and v.
   int seen=1<<u;for(int iter=0;iter<z.n;iter++)for(int w=0;w<z.n;w++)if(seen>>w&1){seen|=z.N[w];for(int t=0;t<z.n;t++)if(z.N[t]>>w&1)seen|=1<<t;}
   if(!(seen>>v&1))cross.push_back({u,v});
  }
  // Dense one-way joins can connect many components without changing some values.
  // Try the whole original-component reachability order in both directions first.
  for(int direction=0;direction<2&&!found;direction++){
   Graph h=z;
   for(auto [u,v]:cross)if(direction ? u>v : u<v)h.N[u]|=1<<v;
   if(conn(h)){checks++;if(value(h)==target){repconn[target]=h;minc[target]=h.n;unresolved.erase(target);found=true;}}
  }
  // Then test all connected additions with at most four cross arcs.
  int m=cross.size();
  for(int weight=1;weight<=min(m,4)&&!found;weight++){
   function<void(int,int,Graph)> dfs=[&](int start,int left,Graph g){if(found)return;if(!left){if(conn(g)){checks++;if(value(g)==target){repconn[target]=g;minc[target]=g.n;unresolved.erase(target);found=true;}}return;}for(int i=start;i<=m-left;i++){Graph h=g;auto [u,v]=cross[i];h.N[u]|=1<<v;dfs(i+1,left-1,h);if(found)return;}};
   dfs(0,weight,z);
  }
  if(!found){cout<<"unresolved="<<target<<" ";dumpgraph(cout,z);cout<<" cross_arcs="<<m<<endl;}
 }
 cout<<"six_vertex_bridge_checks="<<checks<<" unresolved="<<unresolved.size()<<endl;failures+=unresolved.size();
 ofstream out("exhaustive_values.txt");for(auto [g,size]:minf){out<<"value="<<g<<" f="<<size<<" fc="<<(minc.count(g)?minc[g]:-1)<<" fsc="<<(mins.count(g)?mins[g]:-1)<<" ";dumpgraph(out,repgraph[g]);out<<"\n";}
 ofstream all("exhaustive_forms.txt");for(int i=0;i<(int)F.size();i++)saveform(all,i);
 ofstream six("six_vertex_witnesses.txt");for(auto [target,z]:candidates){six<<"value="<<target<<" disconnected ";dumpgraph(six,z);if(repconn.count(target)){six<<" connected ";dumpgraph(six,repconn[target]);}six<<"\n";}
 return failures?1:0;
}
