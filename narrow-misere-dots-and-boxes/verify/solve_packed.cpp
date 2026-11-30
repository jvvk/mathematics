// F(n) for one n (P1 minimises her boxes, P2 maximises them), both mover tables packed in one byte per state (nibbles,
// 15 = unknown). Requires F(n) = floor((n-1)/4); exits 1 otherwise. n = 12: about 12 minutes and 4.4 GB.
//   c++ -O2 -std=c++17 -o solve_packed solve_packed.cpp && ./solve_packed 12
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
int n; long long P3[20]; vector<uint8_t> T;
static inline int hcnt(long long hc,int i){return (hc/P3[i])%3;}
static inline long long idx(unsigned v,long long hc){return hc*(1LL<<(n+1))+v;}
static inline int complete(unsigned v,long long hc,int i){return ((v>>i)&1)&&((v>>(i+1))&1)&&hcnt(hc,i)==2;}
static inline int apply(unsigned &v,long long &hc,int m){
  if(m<=n){ v|=1u<<m; int k=0; if(m>0&&complete(v,hc,m-1))k++; if(m<n&&complete(v,hc,m))k++; return k;}
  int i=m-n-1; hc+=P3[i]; return complete(v,hc,i)?1:0;}
static inline bool legal(unsigned v,long long hc,int m){ if(m<=n) return !((v>>m)&1); return hcnt(hc,m-n-1)<2; }
static inline bool over(unsigned v,long long hc){ if(v!=(1u<<(n+1))-1) return false; for(int i=0;i<n;i++) if(hcnt(hc,i)<2) return false; return true;}
int F(int who,unsigned v,long long hc){
  if(over(v,hc)) return 0; long long k=idx(v,hc); int sh= who==1?0:4; int c=(T[k]>>sh)&15; if(c!=15) return c;
  int best= who==1? 99:-1;
  for(int m=0;m<=2*n;m++){ if(!legal(v,hc,m)) continue; unsigned v2=v; long long h2=hc; int cc=apply(v2,h2,m);
    int val = cc? ((who==1?cc:0) + F(who,v2,h2)) : F(3-who,v2,h2);
    if(who==1? val<best : val>best) best=val; }
  T[k]=(T[k]&~(15<<sh))|(best<<sh); return best;}
int main(int argc,char**argv){ n=atoi(argv[1]); P3[0]=1; for(int i=1;i<20;i++) P3[i]=P3[i-1]*3;
  long long S=P3[n]*(1LL<<(n+1)); T.assign(S,0xFF); int f=F(1,0,0);
  printf("n=%d F(P1 boxes, P1 min / P2 max)=%d  floor((n-1)/4)=%d  floor((n-1)/3)=%d\n",n,f,(n-1)/4,(n-1)/3);
  if (f != (n-1)/4) { printf("FAIL: F(%d) = %d differs from floor((n-1)/4)\n", n, f); return 1; }
  printf("PACKED PASSED\n"); return 0; }
