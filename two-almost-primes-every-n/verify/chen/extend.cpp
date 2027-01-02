#ifdef NDEBUG
#error "assertions are part of the proof: build without -DNDEBUG"
#endif
#include <cstdint>
#include <vector>
#include <thread>
#include <cstdio>
#include <cassert>
#include <algorithm>
using namespace std;
using I=int64_t;
using U=uint64_t;
constexpr int W=32768,P=128,L=64*W,root=2100000;
constexpr I start=5000000,step=50000000000LL;
static bool marked[root+1];
static vector<int> primes;
struct Mask {
    int len; vector<U> bits;
    Mask(initializer_list<int> factors):len(1){
        for(int p:factors)len*=p;
        bits.resize(len,~U(0));
        for(int p:factors)for(int j=p/2;j<64*len;j+=p)
            bits[j>>6]&=~(U(1)<<(j&63));
    }
    void apply(U* a,I b) const {
        int k=(b/64)%len;
        for(int i=0;i<W;){
            int h=min(W-i,len-k);
            for(int j=0;j<h;j++)a[i+j]&=bits[k+j];
            i+=h;k=0;
        }
    }
};
static const Mask masks[]={{3,5,7,11,13},{17,19,23},{29,31},{37,41},{43,47},{53,59},{61,67},{71,73},{79,83},{89,97}};
struct Result {I total=0,at=0;int maxq=0;};
void check(I lo,I hi,Result* r){
    vector<U> mem(P+W);
    U *a=mem.data()+P;
    for(I b=(lo/64-P)*64;b<=hi;b+=L){
        fill(a,a+W,~U(0));
        for(auto& m:masks)m.apply(a,b);
        for(int p:primes)if(p>97){
            I j=I(p)*p/2-b;
            if(j>=L)break;
            if(j<0)j+=((-j+p-1)/p)*p;
            for(int k=int(j);k<L;k+=p)a[k>>6]&=~(U(1)<<(k&63));
        }
        for(int k=0;k<W;k++){
            I i=b+64*k;
            if(i+63<lo||i>hi)continue;
            U missing=~U(0);
            if(i<lo)missing&=~U(0)<<(lo-i);
            if(i+63>hi)missing&=~U(0)>>(i+63-hi);
            r->total+=__builtin_popcountll(missing);
            for(int q:primes){
                assert(q<64*P);
                int j=k-(q>>6),s=q&63;
                U last=missing;
                missing &= ~((a[j]<<s)|(a[j-1]>>(64-s)));
                if(!missing){
                    if(q>r->maxq){r->maxq=q;r->at=i+__builtin_ctzll(last);}
                    break;
                }
            }
            assert(!missing);
        }
        copy(a+W-P,a+W,a-P);
    }
    assert(r->total==hi-lo+1);
}
int main(int argc,char**){
    for(int p=2;p<=root;p++)if(!marked[p]){
        if(p>2)primes.push_back(p);
        for(I i=I(p)*p;i<=root;i+=p)marked[i]=true;
    }
    for(int block=(argc==1?0:10);block<40;block++){
        I lo=block?step*block+1:start,hi=step*(block+1);
        assert(2*hi+1<I(root)*root);
        constexpr int T=8;
        thread jobs[T];Result res[T],out;
        for(int j=0;j<T;j++) jobs[j]=thread(check,lo+(hi-lo+1)*j/T,lo+(hi-lo+1)*(j+1)/T-1,res+j);
        for(int j=0;j<T;j++){
            jobs[j].join();
            out.total+=res[j].total;
            if(res[j].maxq>out.maxq)out.maxq=res[j].maxq,out.at=res[j].at;
        }
        assert(out.total==hi-lo+1);
        printf("%lld..%lld count=%lld max_q=%d at=%lld\n",(long long)lo*2+1,(long long)hi*2+1,(long long)out.total,out.maxq,(long long)out.at*2+1);
        fflush(stdout);
    }
}
