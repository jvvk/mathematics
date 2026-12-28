/* Exhaustive max of F(d) = sum over ordered pairs |d_i - d_j|^3 over ALL threshold graphs on n vertices.
   Threshold graphs <-> creation sequences s in {0,1}^n with s_1 = 0 (2^(n-1) sequences, each graph at least once).
   Degree of vertex i: s_i*(i-1) + #{j>i : s_j = 1}. F computed from the degree histogram in O(n) by a sweep with
   prefix sums of c, c*v, c*v^2, c*v^3 (all exact in unsigned 128-bit). Prints max, the split value, and the number
   of sequences attaining the max. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
static void p128(i128 x){char b[64];int i=63;b[i--]=0;if(!x){putchar('0');return;}while(x){b[i--]='0'+(int)(x%10);x/=10;}fputs(b+i+1,stdout);}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long long N=1LL<<(n-1);
  i128 best=-1; long long hits=0; long long bestmask=0;
  int cnt[64];
  for(long long m=0;m<N;m++){
    memset(cnt,0,sizeof(int)*n);
    int later=0;
    for(int i=n-1;i>=0;i--){ int s = (i==0)?0:(int)((m>>(i-1))&1); cnt[s*i+later]++; later+=s; }
    /* F = 2 * sum_{a<b} c_a c_b (b-a)^3 */
    i128 S0=0,S1=0,S2=0,S3=0,F=0;
    for(int v=0;v<n;v++){ if(!cnt[v]) continue; i128 c=cnt[v],b=v;
      F += c*(b*b*b*S0 - 3*b*b*S1 + 3*b*S2 - S3);
      S0+=c; S1+=c*b; S2+=c*b*b; S3+=c*b*b*b; }
    F*=2;
    if(F>best){best=F;hits=1;bestmask=m;} else if(F==best) hits++;
  }
  i128 split=0; int ks=0;
  for(int k=0;k<n;k++){ i128 v=(i128)2*k*(n-k)*(i128)(n-1-k)*(n-1-k)*(n-1-k); if(v>split){split=v;ks=k;} }
  printf("n=%d max=",n); p128(best); printf(" split(k=%d)=",ks); p128(split);
  printf(" hits=%lld %s\n",hits, best==split?"OK":"MISMATCH");
  return best==split?0:1;
}
