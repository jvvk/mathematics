// P/N for the 3-row pawn game on positions (core K, b, c, d): K = multiset of <= 3 columns containing row A
// (types A=1, AB=3, AC=5, ABC=7), b B-only, c C-only, d BC columns. Universe closed under moves.
// Domain: every position with at most T pawns (core pawns + b + c + 2d <= T); it is closed under moves, since every
// move lowers the pawn count. Usage: ./cores T > P.txt; output: one line per P-position "K b c d" (K as type digits).
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <functional>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
int T;
vector<vector<int>> cores;            // sorted type lists
map<vector<int>,int> cid;
vector<uint8_t> isP;                  // index (k,b,c,d)
inline size_t idx(int k,int b,int c,int d){ return (((size_t)k*(T+1)+b)*(T+1)+c)*(T/2+1)+d; }
inline bool inD(int b,int c,int d){ return b>=0&&c>=0&&d>=0; } // every move lowers the pawn total, so targets are in the domain
int pawns(const vector<int>&K){int s=0; for(int t:K) s+=__builtin_popcount(t); return s;}
bool P(int k,int b,int c,int d){ return isP[idx(k,b,c,d)]; }
// add a non-A column type s (0, 2=B, 4=C, 6=BC) to (b,c,d)
inline void addcol(int s,int&b,int&c,int&d){ if(s==2)b++; else if(s==4)c++; else if(s==6)d++; }
bool anyMoveToP(int k,int b,int c,int d){
  const vector<int>&K=cores[k]; int n=K.size();
  // column moves on non-core columns
  if(b>0&&P(k,b-1,c,d))return true;
  if(c>0&&P(k,b,c-1,d))return true;
  if(d>0&&(P(k,b,c,d-1)||P(k,b+1,c,d-1)||P(k,b,c+1,d-1)))return true;
  // column moves on core columns
  for(int i=0;i<n;i++){ if(i&&K[i]==K[i-1])continue; int t=K[i];
    for(int s=(t-1)&t;;s=(s-1)&t){ vector<int>K2=K; K2.erase(K2.begin()+i); int bb=b,cc=c,dd=d;
      if(s&1){K2.push_back(s);} else addcol(s,bb,cc,dd);
      sort(K2.begin(),K2.end()); if(inD(bb,cc,dd)&&P(cid[K2],bb,cc,dd))return true; if(s==0)break; } }
  // row A: remove A from a nonempty subset of core columns (by index mask)
  for(int m=1;m<(1<<n);m++){ vector<int>K2; int bb=b,cc=c,dd=d;
    for(int i=0;i<n;i++){ if(m>>i&1) addcol(K[i]&~1,bb,cc,dd); else K2.push_back(K[i]); }
    sort(K2.begin(),K2.end()); if(inD(bb,cc,dd)&&P(cid[K2],bb,cc,dd))return true; }
  // rows B and C: core part mask over columns containing the row; then x singles, y BC
  for(int row: {2,4}){
    for(int m=0;m<(1<<n);m++){ bool ok=true; for(int i=0;i<n;i++) if((m>>i&1)&&!(K[i]&row)) ok=false; if(!ok)continue;
      vector<int>K2; for(int i=0;i<n;i++) K2.push_back((m>>i&1)?(K[i]&~row):K[i]); sort(K2.begin(),K2.end()); int k2=cid[K2];
      int S = row==2? b : c;  // singles of this row
      for(int y=0;y<=d;y++) for(int x=0;x<=S;x++){ if(m==0&&x==0&&y==0)continue;
        int bb=b,cc=c,dd=d-y; if(row==2){bb=b-x; cc=c+y;} else {cc=c-x; bb=b+y;}
        if(inD(bb,cc,dd)&&P(k2,bb,cc,dd))return true; } } }
  return false;
}
int main(int argc,char**argv){ T=atoi(argv[1]);
  int ty[4]={1,3,5,7};
  for(int n=0;n<=3;n++){ vector<int>K; function<void(int,int)> rec=[&](int st,int left){ if(!left){cid[K]=cores.size(); cores.push_back(K); return;} for(int i=st;i<4;i++){K.push_back(ty[i]); rec(i,left-1); K.pop_back();} }; rec(0,n); }
  // also intermediate cores with types... all core types contain A: {1,3,5,7}; done.
  isP.assign((size_t)cores.size()*(T+1)*(T+1)*(T/2+1),0);
  // order: by total pawns (core pawns + b + c + 2d) increasing
  vector<array<int,5>> order;
  for(int k=0;k<(int)cores.size();k++) for(int b=0;b<=T;b++) for(int c=0;b+c<=T;c++) for(int d=0;b+c+2*d+pawns(cores[k])<=T;d++)
    order.push_back({pawns(cores[k])+b+c+2*d,k,b,c,d});
  sort(order.begin(),order.end());
  for(auto&o:order){ int k=o[1],b=o[2],c=o[3],d=o[4]; isP[idx(k,b,c,d)] = !anyMoveToP(k,b,c,d); }
  for(auto&o:order){ int k=o[1],b=o[2],c=o[3],d=o[4]; if(isP[idx(k,b,c,d)]){ for(int t:cores[k]) printf("%d",t); printf(" %d %d %d\n",b,c,d);} }
}
