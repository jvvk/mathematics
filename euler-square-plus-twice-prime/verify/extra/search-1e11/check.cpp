// Counts least k for n=1,...,limit where 4(n-k(k+1)/2)+1 is prime.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
using U = uint64_t;
constexpr int K = 2048;
constexpr int B = 1<<22;
constexpr int T(int k) {return k*(k+1)/2;}
constexpr int H = ((T(K)+63)/64)*64;
static U sieve[(B+H)/64+1], hist[K], missing;
static std::vector<int> primes;
static int record = -1;
static long double best = 0;
static void note(U n, int k) {
    U N=8*n+3, a=2*k+1, p=4*(n-T(k))+1;
    if (n<=U(T(k)) || N!=a*a+2*p) std::abort();
    for(int d:primes) {
        if(U(d)*d>p) break;
        if(p%d==0) std::abort();
    }
    long double ratio=a/std::pow(std::log((long double)N),2);
    if(k>record || ratio>best)
        std::printf("%s%s n=%llu N=%llu k=%d a=%llu p=%llu ratio=%.9Lf\n",
                    k>record?"record":"",ratio>best?"*":"",n,N,k,a,p,ratio);
    best=std::max(best,ratio);
    record=std::max(record,k);
}
int main(int argc,char**argv) {
    if (argc!=2) return 2;
    U limit=std::strtoull(argv[1],nullptr,10);
    if(!limit || limit>1000000000000ULL) return 2;
    int root=1;
    while(U(root)*root<4*limit+1) ++root;
    std::vector<bool> composite(root+1);
    for(int d=3;d<=root;d+=2) if(!composite[d]){
        primes.push_back(d);
        for(U j=U(d)*d;j<=U(root);j+=2*d) composite[j]=true;
    }
    std::printf("limit=%llu K=%d B=%d H=%d root=%d odd_primes=%zu\n",limit,K,B,H,root,primes.size());
    for(U base=0;base<limit;base+=B) {
        // index i represents j = base+1-H+i. Nonpositive j stay zero.
        int len=std::min<U>(B,limit-base), size=H+len;
        int start=base?0:H;
        U first=base?base+1-H:1;
        std::fill_n(sieve,start/64,0);
        std::fill(sieve+start/64,std::end(sieve),~U(0));
        for(int d:primes) {
            U square=U(d)*d;
            if(square>4*(base+len)+1) break;
            // j=(d^2-1)/4 is the first relevant multiple, then step d.
            U j=(square-1)/4;
            if(j<first) j+=((first-j+d-1)/d)*d;
            for(int i=int(j-first)+start;i<size;i+=d)
                sieve[i/64]&=~(U(1)<<(i%64));
        }
        for(int off=0;off<len;off+=64) {
            U left=~U(0)>>std::max(0,off+64-len);
            int old=record;
            int least[64]; U candidates=0;
            for(int k=0;left && k<K;++k){
                int pos=H+off-T(k), w=pos/64, r=pos%64;
                U bits=sieve[w]>>r;
                if(r) bits|=sieve[w+1]<<(64-r);
                U hit=bits&left;
                left^=hit;
                hist[k]+=__builtin_popcountll(hit);
                if(k>old) candidates|=hit;
                if(k>old) while(hit) {
                    least[__builtin_ctzll(hit)]=k;
                    hit&=hit-1;
                }
            }
            // Only indices that can set a record need to be examined.
            while(candidates) {
                int b=__builtin_ctzll(candidates);
                note(base+1+off+b,least[b]);
                candidates&=candidates-1;
            }
            while(left) {
                U n=base+1+off+__builtin_ctzll(left);
                std::printf("uncovered n=%llu N=%llu\n",n,8*n+3);
                ++missing;
                left&=left-1;
            }
        }
        if((base/B)%256==0) std::fflush(stdout);
    }
    U total=0;
    for(int k=0;k<K;++k) if(hist[k]){
        std::printf("hist %d %llu\n",k,hist[k]); total+=hist[k];
    }
    std::printf("covered=%llu uncovered=%llu max_k=%d best_ratio=%.9Lf\n",total,missing,record,best);
    return (total!=limit || missing)?1:0;
}
