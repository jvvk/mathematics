#include <stdio.h>
#include <assert.h>
#ifdef NDEBUG
#error "assertions must be enabled"
#endif
#define LIMIT 10000000
static unsigned char omega[LIMIT+1], repeated[LIMIT+1];
int main(void){
    _Static_assert(sizeof(long)>=8,"use 64 bit long");
    for(long p=2;p<=LIMIT;p++)if(!omega[p]){
        for(long d=p;d<=LIMIT;d*=p)
            for(long i=d;i<=LIMIT;i+=d){
                omega[i]++;
                if(d>p)repeated[i]=1;
            }
    }
    for(int h=1;h<=2;h++){
        int fail=0,worst=0,at=0,total=0;
        for(int n=1+h;n<=LIMIT;n+=2){
            int m=3;
            for(;h*m<n;m+=2){
                int a=n-h*m;
                if(omega[m]==1 && omega[a]==1 && a!=m)break;
            }
            if(h*m>=n){
                printf("exception n=%d\n",n);fail++;
                assert(h==1 ? (n==2||n==4||n==6) : (n==3||n==5||n==7||n==9||n==15));
            }
            else if(m>worst){worst=m;at=n;}
            total++;
        }
        printf("h=%d total=%d exceptions=%d max_prime_m=%d at=%d\n",h,total,fail,worst,at);
        assert(fail==(h==1?3:5));
        assert(h==1 ? (worst==751 && at==3807404) : (worst==743 && at==9456677));
    }
    for(int h=1;h<=2;h++){
        int worst=0,at=0,total=0;
        for(int n=1+h;n<=5000000;n+=2){
            int m=1,found=0;
            int l=n==2?0:n<=1000?1:(n<=36000?6:10);
            int need=l?1+(n-1)/(160*h*l*l):1;
            m=n/(25*h)+1;
            if(!(m%2))m++;
            int start=m;
            for(;25*h*m<24*n;m+=2){
                int a=n-h*m;
                if((m%3==0 || a%3==0) && (m%5==0 || a%5==0))continue;
                if(omega[m]+omega[a]>4 || repeated[m] || repeated[a])continue;
                int x=m,y=a;
                while(y){int t=x%y;x=y;y=t;}
                if(x==1 && ++found==need)break;
            }
            assert(found==need);
            if(m-start>worst){worst=m-start;at=n;}
            total++;
        }
        printf("h=%d total=%d max_span=%d at=%d\n",h,total,worst,at);
    }
}
