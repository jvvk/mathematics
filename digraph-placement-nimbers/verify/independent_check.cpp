#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error "compile without NDEBUG: this check relies on assert"
#endif

// Exact normal-play minimax for P + *k, 0 <= k <= K.
// L[k]: Left wins with Left to move. R[k]: Left wins with Right to move.
constexpr int K = 8;
constexpr unsigned ALL = (1u << (K + 1)) - 1;
struct Outcome { unsigned L, R; };
Outcome slow(unsigned a, unsigned b) {
    unsigned L=0, R=0;
    for (int k=0; k<=K; ++k) {
        unsigned lower=(1u<<k)-1;
        if ((a & (1u<<k)) || (R & lower)) L |= 1u<<k;
        if ((b & (1u<<k)) && ((L & lower)==lower)) R |= 1u<<k;
    }
    return {L,R};
}
Outcome combine(unsigned a, unsigned b) {
    unsigned sentinel=1u<<(K+1);
    int x=__builtin_ctz(((~a)&ALL)|sentinel);
    int y=__builtin_ctz(b|sentinel);
    if (x<y) return {a,0};
    if (y<x) return {ALL,b};
    if (x<=K) return {ALL^(1u<<x),1u<<x};
    return {ALL,0};
}
struct Counts {
    uint64_t graphs=0, instances=0, equal[K+1]={};
};
Counts totals;
void check(int n, unsigned blue, const vector<unsigned>& closed, Counts& count,
           bool compare_slow=false, bool brute_runs=false) {
    unsigned full=(1u<<n)-1;
    vector<Outcome> out(1u<<n);
    vector<int> lambda(1u<<n), rho(1u<<n);
    for (unsigned s=0; s<=full; ++s) {
        unsigned a=0,b=ALL;
        for (unsigned moves=s; moves; moves&=moves-1) {
            int v=__builtin_ctz(moves);
            unsigned t=s & ~closed[v];
            if (blue & (1u<<v)) {
                a |= out[t].R;
                lambda[s]=max(lambda[s],1+lambda[t]);
            } else {
                b &= out[t].L;
                rho[s]=max(rho[s],1+rho[t]);
            }
        }
        out[s]=combine(a,b);
        if (compare_slow) {
            auto z=slow(a,b);
            assert(z.L==out[s].L && z.R==out[s].R);
        }
        // Check deletion monotonicity on every induced subposition.
        for (unsigned v=s; v; v&=v-1) {
            unsigned t=s & ~(v & -v);
            assert(lambda[t]<=lambda[s] && rho[t]<=rho[s]);
        }
    }
    if (brute_runs) {
        // Separate oracle: enumerate permutations, test pairwise survival.
        for (unsigned colour : {blue, full^blue}) {
            vector<int> p;
            for (int v=0;v<n;++v) if (colour&(1u<<v)) p.push_back(v);
            int longest=0;
            do {
                unsigned deleted=0;
                int length=0;
                for (int v:p) {
                    if (deleted&(1u<<v)) break;
                    deleted |= closed[v];
                    longest=max(longest,++length);
                }
            } while (next_permutation(p.begin(),p.end()));
            assert(longest==(colour==blue ? lambda[full] : rho[full]));
        }
    }
    auto z=out[full];
    for (int m=1;m<=K;++m) if (!(z.L&(1u<<m))) {
        unsigned candidates=z.L & ((1u<<m)-1);
        count.instances+=__builtin_popcount(candidates);
        assert(!(candidates & ~((1u<<lambda[full])-1)));
    }
    for (int k=0;k<=K;++k) if (!(z.L&(1u<<k)) && (z.R&(1u<<k))) {
        ++count.equal[k];
        assert(__builtin_popcount(blue)>=k);
        assert(n-__builtin_popcount(blue)>=k);
        assert(lambda[full]>=k && rho[full]>=k);
    }
    ++count.graphs;
}
void print(const char* label, int n, const Counts& c) {
    cout<<label<<" n="<<n<<" graphs="<<c.graphs<<" lemma_instances="<<c.instances<<" nimber_equalities=";
    for (int k=0;k<=K;++k) cout<<(k?",":"")<<k<<":"<<c.equal[k];
    cout<<" violations=0\n";
}
int main() {
    for (unsigned a=0;a<=ALL;++a) for (unsigned b=0;b<=ALL;++b) {
        auto x=slow(a,b),y=combine(a,b);
        assert(x.L==y.L && x.R==y.R);
    }
    cout<<"minimax_bitset_selftest cases="<<(ALL+1)*(ALL+1)<<" mismatches=0\n";
    for (int n=0;n<=5;++n) {
        Counts c;
        uint64_t graphs=1ull<<(n*(n-1));
        for (uint64_t code=0;code<graphs;++code) {
            vector<unsigned> closed(n);
            int shift=0;
            for (int v=0;v<n;++v) {
                closed[v]=1u<<v;
                for (int w=0;w<n;++w) if (v!=w) {
                    if (code&(1ull<<shift)) closed[v]|=1u<<w;
                    ++shift;
                }
            }
            // Every colouring can be relabelled so its blue vertices come first.
            for (int b=0;b<=n;++b)
                check(n,(1u<<b)-1,closed,c,n<=4,n<=4);
        }
        print("exhaustive",n,c);
        totals.graphs+=c.graphs;totals.instances+=c.instances;
        for (int k=0;k<=K;++k) totals.equal[k]+=c.equal[k];
    }
    print("total",5,totals);
    // Reproducible larger tests, including empty/complete/one-way/dense/sparse graphs.
    mt19937_64 rng(20261130);
    for (int n=6;n<=12;++n) {
        Counts c;
        for (int rep=0;rep<1000;++rep) {
            vector<unsigned> closed(n);
            int threshold=rep%5; // arc probabilities 0,1/4,1/2,3/4,1
            for (int v=0;v<n;++v) {
                closed[v]=1u<<v;
                for (int w=0;w<n;++w) if (v!=w && int(rng()%4)<threshold)
                    closed[v]|=1u<<w;
            }
            check(n,unsigned(rng())&((1u<<n)-1),closed,c);
        }
        print("random",n,c);
    }
    cout<<"ALL CHECKS PASSED (assertions enabled)\n";
}
