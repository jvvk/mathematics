#include <string>
#include <algorithm>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <random>
using namespace std;
using V=vector<int>;
const int L=240,T=8*L,U=L,W=L+1;
mt19937 gen(31337);
int pick(int n){return gen()%n;}
struct Graph {
 char kind;
 int lo,hi;
 V mate, path,pos,seen,log;
 vector<V> g;
 Graph(char k,int a,int n):kind(k),lo(k=='B'?2*a:a),hi(k=='B'?2*n:n),mate(hi,-1),pos(hi,-1),seen(hi),g(hi){
   for(int x=lo;x<hi;x++)for(int t=1;t*t*t<=2*n;t++){
     int y=k=='B'?2*(t*t*t-1-x/2)+1-x%2:t*t*t-(k=='G'?2:1)-x;
     if(y>=lo && y<hi && x!=y)g[x].push_back(y);
   }
 }
 void child(int x,int y){
   int h=hi;
   for(int u:{x,y}){
     g.emplace_back();pos.push_back(-1);seen.push_back(0);
     mate.push_back(hi==h?h+1:h);
     for(int t=1;t*t*t<=2*(kind=='B'?u/2:u)+4;t++){
       int v=kind=='B'?2*(t*t*t-1-u/2)+1-u%2:t*t*t-(kind=='G'?2:1)-u;
       if(v>=lo&&v<core){g[v].push_back(hi);g[hi].push_back(v);}
     }
     ++hi;
   }
 }
 int core=0;
 void setup(int a,int b){
   core=hi;
   for(int i=0;i<(kind=='B'?8:kind=='H'?4:3);i++){
     int j=(kind=='G'?6:7)-i;
     int d=(i<a)-(j<b)+(a<b);
     int x=8*U+(d<0?j:i),y=8*W+(d>0?i:j);
     if(kind=='B')child(2*x+(d<0),2*y+(d<=0));
     else child(x,y);
   }
   if(kind=='G'){child(8*U+3,8*W+3);child(8*U+7,8*W+7);}
 }
 void push(int v){pos[v]=path.size();path.push_back(v);}
 void rot(int j){
   reverse(path.begin()+j+1,path.end());
   for(int i=j+1;i<path.size();i++)pos[path[i]]=i;
   log.push_back(j);
 }
 bool mix(){
   int n=path.size(),u=path.back(),count=0,j=-1;
   for(int v:g[u])if(pos[v]>=0&&pos[v]<n-2&&mate[v]!=path[pos[v]+1]&&pick(++count)==0)j=pos[v];
   if(j<0)return false;
   rot(j);return true;
 }
 // Find a sequence of rotations keeping the left endpoint fixed.
 int epoch=0;
 struct Node{int u,parent,pivot;};
 vector<Node> q;
 template<class Pred> bool findend(Pred ok){
   int n=path.size();
   if(ok(path.back()))return true;
   for(int trial=0;trial<40;trial++){
     if(trial)for(int j=0;j<7;j++)if(!mix())break;
     ++epoch;
     q.clear();q.push_back({path.back(),-1,-1});seen[path.back()]=epoch;
     V piv;
     for(int s=0;s<q.size();s++){
       int u=q[s].u;
       piv.clear();for(int z=s;z;z=q[z].parent)piv.push_back(q[z].pivot);
       if(ok(u)){for(auto it=piv.rbegin();it!=piv.rend();it++)rot(*it);return true;}
       for(int v:g[u]){
         int j=pos[v];if(j<0)continue;
         for(auto it=piv.rbegin();it!=piv.rend();it++)if(j>*it)j=n+*it-j;
         if(j>=n-2)continue;
         int i=j+1;
         for(int p:piv)if(i>p)i=n+p-i;
         int w=path[i];if(mate[v]==w||seen[w]==epoch)continue;
         seen[w]=epoch;q.push_back({w,s,j});
       }
     }
   }
   return false;
 }
 bool adjacent(int u,int v){return find(g[u].begin(),g[u].end(),v)!=g[u].end();}
 bool finish(int end){
   return findend([&](int u){return end<0?adjacent(path[0],u):u==end;});
 }
 void init(int n,int start,int end){
   for(int trial=0;trial<150;trial++){
     fill(pos.begin(),pos.end(),-1);path.clear();log.clear();push(start);
     int stuck=0;
     while(path.size()<n-lo){
       int u=path.back(),best=-1,score=1000,c=0;
       for(int v:g[u])if(v<n&&pos[v]<0){
         int deg=0;
         for(int w:g[mate[v]<0?v:mate[v]])if(w<n&&pos[w]<0)deg++;
         if(deg<score){score=deg;best=v;c=1;}
         else if(deg==score&&pick(++c)==0)best=v;
       }
       if(best<0){
         if(++stuck>5*n||!mix())break;
       }else{
         push(best);if(mate[best]>=0)push(mate[best]);stuck=0;
       }
     }
     if(path.size()==n-lo&&finish(end))return;
   }
   fprintf(stderr,"init failed %c %d %d %d size %zu\n",kind,n,start,end,path.size());exit(1);
 }
 void print(const V& a){for(int x:a)printf("%d ",x);puts("");}
 void base(){
   int f=kind=='B'?2:1;
   init(f*T,f*U,f*W+(f-1));print(path);
   for(int v=f*T;v<f*8*T;v++){
     log.clear();
     if(!findend([&](int u){return adjacent(v,u);})){
       fprintf(stderr,"extend failed %c %d\n",kind,v);exit(1);
     }
     push(v);log.push_back(-1);
     if(!finish(f*W+(f==2?v%2:0))){
       fprintf(stderr,"finish failed %c %d\n",kind,v);exit(1);
     }
     print(log);
   }
 }
};
int main(int argc,char **argv){
 if(argc==2 && string(argv[1])=="upper"){
   const int first=950,last=15359;
   Graph g('G',0,last);
 g.init(first,0,-1);g.print(g.path);
 for(int x=first;x<last;x++){
   g.log.clear();
   if(!g.findend([&](int u){return g.adjacent(x,u);})){
     fprintf(stderr,"failed to extend to %d\n",x+1);return 1;
   }
   g.push(x);g.log.push_back(-1);
   if(!g.finish(-1)){
     fprintf(stderr,"failed to close at %d\n",x+1);return 1;
   }
   g.print(g.log);
 }
   return 0;
 }

 for(char k:{'B','H','G','F'}){
   for(int a=0;a<8;a++)for(int d=0;d<=(k=='B');d++){
     int b=(a+8-d)%8;
     Graph g(k=='F'?'G':k,k=='F'?0:L,T);
     g.setup(a,b);
     fprintf(stderr,"core %c %d %d\n",k,a,b);
     g.init(g.hi,g.lo,k=='F'?-1:k=='B'?2*W+1-d:W);
     g.print(g.path);
   }
 }
 for(char k:{'G','H','B'}){
   fprintf(stderr,"base %c\n",k);
   Graph g(k,L,8*T);g.base();
 }
 return 0;
}
