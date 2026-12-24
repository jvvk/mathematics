// Enumerate integer right triangles with area+perimeter = A <= X.
// Inradius r, u = a-2r <= v = b-2r, uv = 2r^2, A = (r+2)(3r+u+v).
// Output: histogram of R(A), and every A with R(A) >= 3 with its triangles (r,u,v).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64;
typedef struct { u64 A; uint32_t r; uint32_t u; } T;
static int cmp(const void*a,const void*b){u64 x=((T*)a)->A,y=((T*)b)->A;return x<y?-1:x>y;}
int main(int argc,char**argv){
  double X=atof(argv[1]); u64 Xi=(u64)X;
  u64 rmax=(u64)sqrt(X/5.8)+2;
  int *spf=calloc(rmax+1,sizeof(int));
  for(u64 i=2;i<=rmax;i++) if(!spf[i]) for(u64 j=i;j<=rmax;j+=i) if(!spf[j]) spf[j]=i;
  size_t cap=1<<24,n=0; T*t=malloc(cap*sizeof(T));
  u64 divs[100000];
  for(u64 r=1;r<=rmax;r++){
    // factor 2r^2
    u64 p[32]; int e[32]; int np=0; u64 x=r;
    while(x>1){u64 q=spf[x]; int c=0; while(x%q==0){x/=q;c++;} p[np]=q;e[np]=2*c;np++;}
    // add factor 2
    int found=0; for(int i=0;i<np;i++) if(p[i]==2){e[i]++;found=1;}
    if(!found){p[np]=2;e[np]=1;np++;}
    int nd=1; divs[0]=1;
    for(int i=0;i<np;i++){int cur=nd; u64 pw=1; for(int k=1;k<=e[i];k++){pw*=p[i]; for(int j=0;j<cur;j++) divs[nd++]=divs[j]*pw;}}
    u64 N=2*r*r;
    for(int j=0;j<nd;j++){u64 u=divs[j]; u64 v=N/u; if(u>v) continue;
      unsigned __int128 A=(unsigned __int128)(r+2)*(3*r+u+v);
      if(A>Xi) continue;
      if(n==cap){cap*=2;t=realloc(t,cap*sizeof(T));}
      t[n].A=(u64)A;t[n].r=r;t[n].u=u;n++;}
  }
  qsort(t,n,sizeof(T),cmp);
  long hist[64]={0}; double nextP=100; long cum[40][8]={{0}}; int ip=0;
  for(size_t i=0;i<n;){size_t j=i;while(j<n&&t[j].A==t[i].A)j++; int k=j-i;
    while((double)t[i].A>nextP){fprintf(stderr,"N_k(1e%d): %ld %ld %ld %ld %ld\n",ip+2,hist[1],hist[2],hist[3],hist[4],hist[5]);nextP*=10;ip++;}
    hist[k<63?k:63]++;
    if(k>=3){printf("A=%llu k=%d :",t[i].A,k); for(size_t m=i;m<j;m++){u64 r=t[m].r,u=t[m].u,v=2*r*r/u; printf(" (r=%llu a=%llu b=%llu)",r,u+2*r,v+2*r);} printf("\n");}
    i=j;}
  fprintf(stderr,"X=%.3g triangles=%zu\n",X,n);
  for(int k=1;k<64;k++) if(hist[k]) fprintf(stderr,"R=%d: %ld\n",k,hist[k]);
  return 0;}
