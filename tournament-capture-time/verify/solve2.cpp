// Exact capture time of the two-cop game on a digraph, by iteration over all positions. Knows nothing of the construction.
// D[C] after t steps = robber vertices from which cops on C, to move, capture within t rounds.
#include <bitset>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using namespace std; typedef bitset<1024> B;
int main(){int n;if(!(cin>>n)||n<2||n>1024){puts("bad input");return 2;}vector<string>a(n);for(auto&s:a)cin>>s;vector<B>N(n);vector<vector<int>>L(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i==j||a[i][j]=='1'){N[i][j]=1;L[i].push_back(j);}
 B all;for(int i=0;i<n;i++)all[i]=1;
 for(int i=0;i<n;i++)if(N[i]==all){puts("cop number 1");return 0;}
 // one cop: with no dominating vertex the robber always evades (Hill); checked here as well
 {vector<B>D=N;bool ch=true;while(ch){ch=false;vector<B>T(n);for(int c=0;c<n;c++)for(int z=0;z<n;z++)if((N[z]&~D[c]).none())T[c][z]=1;
  for(int c=0;c<n;c++){B x=D[c];for(int d:L[c])x|=T[d];if(x!=D[c]){D[c]=x;ch=true;}}} for(int c=0;c<n;c++)if(D[c]==all){puts("one cop wins");return 0;}}
 auto id=[&](int i,int j){return i*n+j;};vector<B>D(n*n),T(n*n),U(n*n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[id(i,j)]=N[i]|N[j];
 for(int t=1;;t++){for(auto&x:D)if(x==all){printf("n %d cop number 2 capture time %d\n",n,t);return 0;}
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){B r;const B q=~D[id(i,j)];for(int z=0;z<n;z++)if((N[z]&q).none())r[z]=1;T[id(i,j)]=T[id(j,i)]=r;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){B r;for(int c:L[i])r|=T[id(c,j)];U[id(i,j)]=r;}
  bool ch=false;for(int i=0;i<n;i++)for(int j=0;j<n;j++){B r=D[id(i,j)];for(int d:L[j])r|=U[id(i,d)];if(r!=D[id(i,j)]){D[id(i,j)]=r;ch=true;}}
  if(!ch){printf("n %d two cops lose\n",n);return 0;}}}
