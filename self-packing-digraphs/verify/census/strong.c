// Self-packing of digraphs: read digraph6 on stdin (nauty directg output); for each digraph D test
//   P      : some permutation s with s(A) disjoint from A (D packs with itself)
//   FPF    : such s with no fixed point
//   FIX(v) : for every v, such s with s(v) = v
//   MOVE(v): for every v, such s with s(v) != v
//   MAP    : for every u != w, such s with s(u) = w
// Backtracking over s with arc checks as soon as both ends are assigned. Prints counts and the first
// few failures of each test (as digraph6 lines).
// Usage: strong [map] [expected_noFPF]  (defaults 0, 0). Exit status 1 if some digraph does not pack, or if the
// number without a fixed-point-free packing differs from the expected count. FIX/MOVE/MAP counts are informational.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U;
static int n; static U out[16];           // out[x] bit y: arc x->y
static int s[16], used, ord[16];
static int req_from=-1, req_to=-1, fpf=0, forbid_fix=-1;
static int arc(int x,int y){return (out[x]>>y)&1;}
static int ok_assign(int k){ // vertex x=ord[k] just assigned; check arcs between x and assigned vertices (incl. itself none)
  int x=ord[k];
  for(int j=0;j<=k;j++){int y=ord[j]; if(y==x) continue;
    if(arc(x,y)&&arc(s[x],s[y]))return 0; if(arc(y,x)&&arc(s[y],s[x]))return 0;}
  return 1;}
static int search(int k){
  if(k==n) return 1;
  int x=ord[k];
  for(int c=0;c<n;c++){ if(used>>c&1) continue;
    if(fpf&&c==x) continue; if(x==forbid_fix&&c==x) continue;
    if(x==req_from&&c!=req_to) continue;
    s[x]=c; used|=1u<<c; if(ok_assign(k)&&search(k+1)){used&=~(1u<<c);return 1;} used&=~(1u<<c);}
  return 0;}
static int run(int rf,int rt,int f,int ff){req_from=rf;req_to=rt;fpf=f;forbid_fix=ff;used=0;
  // order: required vertex first, then by degree descending
  int deg[16]; for(int i=0;i<n;i++){deg[i]=__builtin_popcount(out[i]); for(int j=0;j<n;j++) deg[i]+=arc(j,i);}
  int k=0; if(rf>=0) ord[k++]=rf;
  int taken[16]={0}; if(rf>=0) taken[rf]=1;
  while(k<n){int b=-1; for(int i=0;i<n;i++) if(!taken[i]&&(b<0||deg[i]>deg[b])) b=i; taken[b]=1; ord[k++]=b;}
  return search(0);}
static int parse(const char*l){ // digraph6: '&' N(n) then n*n bits row-major
  if(l[0]!='&')return 0; n=l[1]-63; memset(out,0,sizeof out); int bit=0; const char*p=l+2;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){int byte=bit/6, off=5-bit%6; if(((p[byte]-63)>>off)&1) out[i]|=1u<<j; bit++;}
  return 1;}
int main(int argc,char**argv){ int doMap = argc>1 && atoi(argv[1]);
  char line[256]; long cnt=0, fP=0, fF=0, fFix=0, fMove=0, fMap=0; int shown[5]={0};
  while(fgets(line,sizeof line,stdin)){ if(!parse(line)) continue; cnt++; line[strcspn(line,"\n")]=0;
    if(!run(-1,-1,0,-1)){ fP++; if(shown[0]++<5) printf("NOT PACKABLE %s\n",line); continue; }
    if(!run(-1,-1,1,-1)){ fF++; if(shown[1]++<5) printf("no FPF %s\n",line); }
    int bad=0; for(int v=0;v<n&&!bad;v++) if(!run(v,v,0,-1)) bad=1;
    if(bad){fFix++; if(shown[2]++<5) printf("FIX fails %s\n",line);}
    bad=0; for(int v=0;v<n&&!bad;v++) if(!run(-1,-1,0,v)) bad=1;
    if(bad){fMove++; if(shown[3]++<5) printf("MOVE fails %s\n",line);}
    if(doMap){ bad=0; for(int u=0;u<n&&!bad;u++) for(int w=0;w<n&&!bad;w++) if(u!=w&&!run(u,w,0,-1)) bad=1;
      if(bad){fMap++; if(shown[4]++<5) printf("MAP fails %s\n",line);} }
  }
  printf("digraphs %ld | not packable %ld | no FPF %ld | FIX fails %ld | MOVE fails %ld | MAP fails %ld%s\n",cnt,fP,fF,fFix,fMove,fMap,doMap?"":" (MAP not tested)");
  long want = argc>2 ? atol(argv[2]) : 0;
  if(fP!=0||fF!=want){fprintf(stderr,"FAIL: not packable %ld (expected 0), no FPF %ld (expected %ld)\n",fP,fF,want);return 1;}
  return 0;}
