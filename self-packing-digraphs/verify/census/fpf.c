// Census checker: for each digraph6 line, test for a fixed-point-free packing; if none, test for any packing.
// Prints one summary line "digraphs N fpf_fail F notpack P" plus up to 20 failing digraph6 lines.
// Usage: fpf [map] [expected_fpf_fail]  (default 0; the expected count is the last argument, and an optional
// first argument is ignored so that fpf and strong take the same arguments). Exit status 1 if some digraph does not pack, or if the number of
// digraphs without a fixed-point-free packing differs from the expected count; 0 otherwise.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned int U;
static int n; static U out[16]; static int s[16], ord[16]; static U used; static int fpf;
static int arc(int x,int y){return (out[x]>>y)&1;}
static int ok(int k){int x=ord[k]; for(int j=0;j<k;j++){int y=ord[j];
  if(arc(x,y)&&arc(s[x],s[y]))return 0; if(arc(y,x)&&arc(s[y],s[x]))return 0;} return 1;}
static int search(int k){ if(k==n)return 1; int x=ord[k];
  for(int c=0;c<n;c++){ if(used>>c&1)continue; if(fpf&&c==x)continue;
    s[x]=c; used|=1u<<c; if(ok(k)&&search(k+1)){used&=~(1u<<c);return 1;} used&=~(1u<<c);} return 0;}
static int run(int f){fpf=f;used=0;int deg[16],t[16]={0};
  for(int i=0;i<n;i++){deg[i]=__builtin_popcount(out[i]);for(int j=0;j<n;j++)deg[i]+=arc(j,i);}
  for(int k=0;k<n;k++){int b=-1;for(int i=0;i<n;i++)if(!t[i]&&(b<0||deg[i]>deg[b]))b=i;t[b]=1;ord[k]=b;}
  return search(0);}
static int parse(const char*l){if(l[0]!='&')return 0;n=l[1]-63;memset(out,0,sizeof out);int bit=0;const char*p=l+2;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(((p[bit/6]-63)>>(5-bit%6))&1)out[i]|=1u<<j;bit++;}return 1;}
int main(int argc,char**argv){char line[256];long N=0,F=0,P=0;int shown=0;long want=argc>1?atol(argv[argc-1]):0;
  while(fgets(line,sizeof line,stdin)){if(!parse(line))continue;N++;
    if(!run(1)){F++; int p=run(0); if(!p)P++; if(shown++<20){line[strcspn(line,"\n")]=0;printf("%s %s\n",p?"NOFPF":"NOTPACK",line);}}}
  printf("digraphs %ld fpf_fail %ld notpack %ld\n",N,F,P);
  if(P!=0||F!=want){fprintf(stderr,"FAIL: notpack %ld (expected 0), fpf_fail %ld (expected %ld)\n",P,F,want);return 1;}
  return 0;}
