// Exact verification by shifts of a segmented prime bitmap.
// Bit i represents 2*i+1, both as a prime candidate and as a target.
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
#include <string.h>
#define LIMIT 100000000001LL
#define ROOT 320000
#define WORDS (1<<16)
#define PAD 256
#define LEN (WORDS*64LL)
#define FIRST 5000000LL
static unsigned char composite[ROOT+1];
static int primes[ROOT], np;
static uint64_t bits[PAD+WORDS];
static inline uint64_t shift(uint64_t *a,int h){
    int j=h/64,s=h%64;
    return s?(a[-j]<<s)|(a[-j-1]>>(64-s)):a[-j];
}
int main(void){
    assert(1LL*ROOT*ROOT>LIMIT);
    for(int p=2;p<=ROOT;p++)if(!composite[p]){
        if(p>2)primes[np++]=p;
        for(long long j=1LL*p*p;j<=ROOT;j+=p)composite[j]=1;
    }
    const long long end=(LIMIT-1)/2;
    long long total=0;
    int rec[2]={0,0};
    for(long long base=0;base<=end;base+=LEN){
        long long hi=base+LEN-1;if(hi>end)hi=end;
        uint64_t *a=bits+PAD;
        memset(a,255,WORDS*sizeof *a);
        if(!base)a[0]&=~UINT64_C(1);
        for(int u=0;u<np;u++){
            long long p=primes[u];
            if(p*p>2*hi+1)break;
            long long j=(p*p-1)/2-base;
            if(j<0) j+=((-j+p-1)/p)*p;
            for(;j<=hi-base;j+=p)a[j>>6]&=~(UINT64_C(1)<<(j&63));
        }
        for(long long i=base;i<=hi;i+=64){
            if(i+63<FIRST)continue;
            uint64_t mask=UINT64_MAX;
            if(i<FIRST)mask<<=FIRST-i;
            if(hi-i<63)mask>>=63-(hi-i);
            uint64_t missing=mask;
            for(int j=0;missing;j++){
                assert(j<np);
                int q=primes[j];
                assert(q<=64*PAD);
                missing&=~shift(a+(i-base)/64,q);
                if(!missing && q>rec[0])rec[0]=q;
            }
            total+=__builtin_popcountll(mask);
        }
        memcpy(bits,a+WORDS-PAD,PAD*sizeof *a);
        if(base==0 || (base/LEN+1)%1024==0 || hi==end){
            printf("through=%lld total=%lld max_odd_q=%d\n",2*hi+1,total,rec[0]);fflush(stdout);
        }
    }
    assert(total==end-FIRST+1);
    assert(rec[0]==2719);
}
