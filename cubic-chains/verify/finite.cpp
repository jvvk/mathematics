#include <cstdio>
#include <algorithm>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
mt19937 rng(7);
const int M=1200;
int n,top,budget;
int e[M][M],deg[M],need[M],partner[M],used;
vector<int> g[M];
struct Op{int *loc,old;};
vector<Op> trail;
void setto(int& x,int y){trail.push_back({&x,x});x=y;}
bool decide(int i,int j,int y){
 if(e[i][j]!=0)return e[i][j]==y;
 setto(e[i][j],y);setto(e[j][i],y);
 setto(deg[i],deg[i]-1);setto(deg[j],deg[j]-1);
 int a=partner[i], b=partner[j];
 if(y==1){
   setto(need[i],need[i]-1);setto(need[j],need[j]-1);
   setto(used,used+1);
   if(a==j&&used<top)return false;
   setto(partner[a],b);setto(partner[b],a);
   if(used<top-1&&e[a][b]==0&&!decide(a,b,-1))return false;
 }
 for(int x:{i,j}){
   if(deg[x]<need[x]||need[x]<0)return false;
   if(deg[x]&&(need[x]==0||need[x]==deg[x])){
     for(int z:g[x])if(!e[x][z]&&!decide(x,z,need[x]?1:-1))return false;
   }
 }
 return true;
}
bool solve(){
 if(used==top)return true;
 if(--budget<0)return false;
 int best=100,x=0,c=0;
 for(int i=1;i<=top;i++)if(need[i]){
   int s=deg[i]*2+need[i];
   if(s<best){best=s;c=1;x=i;}
   else if(s==best&&rng()%++c==0)x=i;
 }
 int j=0;best=100000;
 for(int k:g[x])if(!e[x][k]){
   int s=deg[k]*2-need[k];
   if(s<best){best=s;c=1;j=k;}
   else if(s==best&&rng()%++c==0)j=k;
 }
 if(!j)return false;
 int h=trail.size();
 for(int y:{1,-1}){
   if(decide(x,j,y)&&solve())return true;
   while(trail.size()>h){auto op=trail.back();trail.pop_back();*op.loc=op.old;}
 }
 return false;
}
bool test(bool chain,int extra){
 top=n+chain;used=0;trail.clear();
 for(int i=1;i<=top;i++){
   g[i].clear();partner[i]=i;need[i]=2;
   fill(e[i],e[i]+top+1,-1);
   if(i<=n)for(int t=1;t*t*t<=2*n;t++){
     int j=t*t*t-i;
     if(j>0&&j<=n&&j!=i)g[i].push_back(j);
   }
   if(chain){
     if(i==top)g[i]={256,extra};
     else if(i==256||i==extra)g[i].push_back(top);
   }
   for(int j:g[i])e[i][j]=0;
   deg[i]=g[i].size();if(deg[i]<2)return false;
 }
 for(int i=1;i<=top;i++)if(need[i]&&deg[i]==need[i])
    for(int j:g[i])if(!e[i][j]&&!decide(i,j,1))return false;
 for(int r=0;r<50;r++){
   budget=4000;
   if(solve()){
     int last=0,i=top;
     for(int k=0;k<top;k++){
       if(i<=n)printf("%d ",i);
       for(int j:g[i])if(j!=last&&e[i][j]==1){last=i;i=j;break;}
     }
     puts("");return true;
   }
   if(budget>0)return false;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3||atoi(argv[1])<385||atoi(argv[2])>949)return 1;
 for(n=atoi(argv[1]);n<=atoi(argv[2]);n++){
   if(n>=473){if(!test(false,0))return 1;continue;}
   int x=1;for(;x<=n;x++)if(x!=256&&test(true,x))break;
   if(x>n)return 1;
 }
}
