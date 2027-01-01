/* Check (A.1) of Dudek-Johnston Lemma A.1: for 2 <= x <= 4e9,
   e^g log x < P(x) := prod_{p<=x} (1-1/p)^{-1} < e^g log x + 2 e^g / sqrt(x).
   P is a step function; the lower bound is tightest as x -> next prime (from below), the upper
   bound (RHS increasing in x) is tightest at x = p. Segmented sieve, long double. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define LIM 4000000000ULL
#define SEG 16777216ULL
int main(void){
  const long double eg = 1.7810724179901979852365041031071795491696L; /* e^gamma */
  unsigned long long r = (unsigned long long)sqrtl((long double)LIM) + 2;
  char *small = calloc(r+1,1); unsigned *bp = malloc(sizeof(unsigned)*r); size_t nb=0;
  for (unsigned long long i=2;i<=r;i++) if(!small[i]){ bp[nb++]=i; for(unsigned long long j=i*i;j<=r;j+=i) small[j]=1; }
  char *seg = malloc(SEG);
  long double P = 1.0L; long double minlow = 1e9L, minup = 1e9L; unsigned long long xlow=0,xup=0, prevp=0, np=0;
  for (unsigned long long lo=2; lo<=LIM+200; lo+=SEG){
    unsigned long long hi = lo+SEG-1; memset(seg,0,SEG);
    for (size_t k=0;k<nb;k++){ unsigned long long p=bp[k]; if(p*p>hi) break;
      unsigned long long s = (lo+p-1)/p*p; if(s<p*p) s=p*p;
      for(unsigned long long j=s;j<=hi;j+=p) seg[j-lo]=1; }
    for (unsigned long long n=lo;n<=hi;n++) if(!seg[n-lo]){
      if (prevp){ /* interval [prevp, n): lower bound at x -> n^- */
        long double x = (long double)(n<=LIM? n : LIM);
        long double m = P - eg*logl(x);
        if (m < minlow){ minlow=m; xlow=n; }
      }
      if (n>LIM) goto done;
      P *= (long double)n/((long double)n-1.0L); np++;
      long double x=(long double)n; long double mu = eg*logl(x) + 2.0L*eg/sqrtl(x) - P;
      if (mu < minup){ minup=mu; xup=n; }
      prevp=n;
    }
  }
done:
  printf("primes=%llu P(4e9)=%.15Lf\nmin lower margin=%.3Le at x->%llu\nmin upper margin=%.3Le at p=%llu\n",np,P,minlow,xlow,minup,xup);
  printf("%s\n", (minlow>0 && minup>0) ? "A.1 HOLDS on [2,4e9]" : "A.1 FAILS");
  return 0; }
