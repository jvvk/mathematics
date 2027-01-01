// independent checker: smallest-prime-factor sieve, Omega by repeated division; threshold K from argv
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define M 30000000
static uint32_t spf[M+1];
static int Om(uint64_t m){int c=0;while(m>1){m/=spf[m];c++;}return c;}
int main(int argc,char**argv){
  int K=atoi(argv[1]); uint64_t LIM=strtoull(argv[2],0,10);
  for(uint64_t i=2;i<=M;i++) if(!spf[i]) for(uint64_t j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
  uint64_t cnt=0,maxm=0; int rec=0; uint64_t at=0;
  for(uint64_t n=11;n<=LIM;n+=8){
    // largest odd a with a*a<n
    uint64_t a=(uint64_t)__builtin_sqrtl((long double)n);
    while(a*a>=n)a--; while((a+1)*(a+1)<n)a++;
    if(a%2==0)a--;
    if(!(a*a<n && (a+2)*(a+2)>=n)){printf("sqrt bug\n");return 1;}
    int t=0,ok=0;
    for(int64_t b=a;b>0;b-=2){
      uint64_t d=n-(uint64_t)b*b; if(d%2){printf("parity\n");return 1;}
      uint64_t m=d/2; if(m>M){printf("FAIL table at n=%llu\n",(unsigned long long)n);return 1;}
      t++; if(m>maxm)maxm=m;
      if(Om(m)<=K){ok=1;break;}
    }
    if(!ok){printf("COUNTEREXAMPLE n=%llu\n",(unsigned long long)n);return 1;}
    if(t>rec){rec=t;at=n;}
    cnt++;
  }
  printf("K=%d checked=%llu max_trials=%d first_at=%llu maxm=%llu\n",K,(unsigned long long)cnt,rec,(unsigned long long)at,(unsigned long long)maxm);
}
