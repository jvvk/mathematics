// Cross-check the incidence matrix and two-run enumeration in split.cpp.
#define main split_main
#include "split.cpp"
#undef main
#include <set>
bool embeds(int x,int j){
 int k=9;
 for(int i=14;i>=0;i--)if(!(((x>>i)^(j>>k))&1))if(--k<0)return true;
 return false;
}
int rev(int j){
 int u=0;for(int i=0;i<10;i++){u=2*u+(j&1);j>>=1;}return u;
}
int main(){
 alarm(55);
 init();
 mt19937 rnd(42);
 vector<pair<int,int>> order;
 vector<int> tris,targets;
 for(int j=1;j<=1022;j++)if(__builtin_popcount((j^(j>>1))&511)==1)targets.push_back(j);
 for(int x=0;x<32768;x++){
   if(embeds(x,0)||embeds(x,1023))continue;
   int a=0;
   for(int j=0;j<1024;j++)a+=embeds(x,j);
   order.emplace_back(a*(100+rnd()%18),x);
   if(__builtin_popcount((x^(x>>1))&16383)==1)tris.push_back(x);
 }
 sort(order.begin(),order.end());assert(order.size()==MAXR);
 for(int i=0;i<MAXR;i++){
   assert(start[i/64]>>(i%64)&1);
   vector<bool> in_list(Y);
   for(int j:listcol[i])in_list[j]=true;
   for(int j=0;j<Y;j++){
      bool h=embeds(order[i].second,j);
      assert(mask[i][j]==h);
      assert(in_list[j]==h);
      assert(bool(miss[j][i/64]>>(i%64)&1)!=h);
   }
 }
 cout<<"verified "<<MAXR*1024<<" incidences including row, column and candidate-list views"<<endl;
 assert(tris.size()==8 && targets.size()==18);
 int bit[1024]{};
 for(int t=1;t<=9;t++){
    int j=(1<<t)-1;
    bit[j]=1<<(2*t-2);bit[1023-j]=1<<(2*t-1);
 }
 for(int j:targets)assert(bit[j]);
 set<int> canonical;
 for(int a=0;a<(1<<18);a++){
   bool ok=true;
   for(int x:tris){
     if(__builtin_popcount(x)==7 || __builtin_popcount(x)==8)continue; // only the four extreme rows used for prefilter
     bool any=false;
     for(int j:targets)if(bit[j]&a)if(embeds(x,j)){any=true;break;}
     if(!any){ok=false;break;}
   }
   assert(ok==bool((a&0x555)&&(a&0xaaa)&&(a&0x15540)&&(a&0x2aa80)));
   if(!ok)continue;
   int c=0,r=0,b=0;
   for(int j:targets)if(bit[j]&a){
      c|=bit[1023-j];r|=bit[rev(j)];b|=bit[1023-rev(j)];
   }
   canonical.insert(min({a,c,r,b}));
   int cc=0,rr=0,bb=0;
   for(int i=0;i<18;i++)if(a>>i&1)cc|=1<<(i^1),rr|=1<<(17-i),bb|=1<<((17-i)^1);
   assert(c==cc && r==rr && b==bb);
 }
 cout<<"verified all 262144 two-run masks. Number of orbits by size"<<endl;
 for(int n=2;n<=13;n++)cout<<n<<" "<<count_if(canonical.begin(),canonical.end(),[&](int a){return __builtin_popcount(a)==n;})<<endl;
}
