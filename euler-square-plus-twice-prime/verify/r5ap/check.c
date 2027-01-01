#include <stdio.h>
#include <stdint.h>
#include <assert.h>
#define M 25000000
static unsigned char omega[M+1];
int main(void) {
    for (int64_t p=2; p<=M; p++)
        if(!omega[p])
            for(int64_t q=p; q<=M; q*=p)
                for(int j=q; j<=M; j+=q) omega[j]++;
    long long a=3, record=0, at=0, checked=0;
    for (long long n=11; n<=13000000000LL; n+=8) {
        if((a+2)*(a+2)<n) a+=2;
        long long b=a;
        for (;;) {
            assert(b>0 && (n-b*b)/2<=M);
            if(omega[(n-b*b)/2]<=4) break;
            b-=2;
        }
        if (1+(a-b)/2>record) {
            record=1+(a-b)/2;
            at=n;
        }
        checked++;
    }
    printf("checked=%lld max_trials=%lld first_at=%lld\n",checked,record,at);
}
