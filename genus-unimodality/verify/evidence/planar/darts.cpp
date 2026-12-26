#include <iostream>
#include <algorithm>
#include <string>
#include <vector>
#include <cassert>
using namespace std;
using U=unsigned long long;
int n,m,perm[120];
vector<int> darts[42];
U hist[44];
// Each dart leaves a vertex. Reverse at its head and follow the cyclic predecessor.
void rec(int v){
 if(v==n){
   U lo=0,hi=0; int f=0;
   for(int i=0;i<2*m;i++){
     if((i<64?lo:hi) & (1ULL<<(i%64))) continue;
     f++; int j=i;
     do { (j<64?lo:hi)|=1ULL<<(j%64); j=perm[j]; }while(j!=i);
   }
   int h=2-n+m-f;assert(h>=0 && h%2==0);hist[h/2]++;return;
 }
 auto &a=darts[v];
 do{
    int prev=a.back();
    for(int k:a) {perm[k^1]=prev;prev=k;}
    rec(v+1);
 }while(next_permutation(a.begin()+1,a.end()));
}
int main(){
 string tag;U tot;
 while(cin>>tag>>n>>m>>tot){
    assert(n<42 && 2*m<=120);
    for(auto &a:darts) a.clear();
    for(auto &h:hist) h=0;
    for(int i=0,u,v;i<m;i++){cin>>u>>v;darts[u].push_back(2*i);darts[v].push_back(2*i+1);}
    rec(0);
    int k=43;while(!hist[k])--k;
    cout<<tag<<" "<<n<<" "<<m-n+1-2*k<<" "<<tot;
    U count=0;
    for(int i=0;i<=k;i++){cout<<" "<<hist[i];count+=hist[i];}
    assert(count==tot);cout<<endl;
 }
}
