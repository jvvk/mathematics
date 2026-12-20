// Exact integer kernels for verify.py. The low bit of a permutation mask
// corresponds to the first admissible permutation in lexicographic order.
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

int hit[4][4], value[1 << 18];
vector<unordered_map<int,int>> memo;

// The coordinator sees the histories but not the relative permutation.
int coordinated(int s) {
    if (!s || value[s]) return value[s];
    int best = 1000;
    for (auto &row : hit)
        for (int mask : row)
            if (s & mask) best = min(best, coordinated(s & ~mask));
    return value[s] = best + __builtin_popcount(s);
}

// w encodes the remaining fixed visits of player two in base four,
// with next visit at the low end and a sentinel 1 above all digits.
int prescribed(int s, int w) {
    if (!s) return 0;
    if (w == 1) return coordinated(s);
    if (int(memo.size()) <= w) memo.resize(w+1);
    auto it = memo[w].find(s);
    if (it != memo[w].end()) return it->second;
    int best = 1000;
    for (int a=0; a<4; ++a)
        best = min(best, prescribed(s & ~hit[a][w%4], w/4));
    return memo[w][s] = best + __builtin_popcount(s);
}

extern "C" void costs(int n, int h, const signed char *words, int16_t *out) {
    int p[] = {0,1,2,3}, k=0;
    do {
        if (p[0] == 0) continue;
        for (int a=0; a<4; ++a) hit[p[a]][a] |= 1 << k;
        ++k;
    } while (next_permutation(p,p+4));
    vector<int> length(n);
    for (int i=0; i<n; ++i)
        while (length[i]<h && words[i*h+length[i]]>=0) ++length[i];
    for (int i=0; i<n; ++i) for (int j=0; j<=i; ++j) {
        int u=i, v=j;
        if (length[u]>length[v]) swap(u,v);
        auto a=words+u*h, b=words+v*h;
        int s=(1<<k)-1, elapsed=0;
        for (int t=0; t<length[u] && s; ++t) {
            elapsed += __builtin_popcount(s);
            s &= ~hit[a[t]][b[t]];
        }
        if (i!=j && s) {
            int w=1;
            for (int l=length[v]-1; l>=length[u]; --l) w=w*4+b[l];
            elapsed += prescribed(s,w);
        }
        out[i*n+j]=out[j*n+i]=elapsed;
    }
}

using I = __int128;
using L = int64_t;
// Each product is widened before multiplication. The checked row norms
// and Cauchy-Schwarz bound the sum of absolute products by 2^53.
extern "C" void gram(int n, const int32_t *z, L *out) {
    for (int i=0; i<n; ++i) for (int j=0; j<=i; ++j) {
        L dot=0;
        for (int k=0; k<n; ++k) dot += L(z[i*n+k])*z[j*n+k];
        out[i*n+j]=out[j*n+i]=dot;
    }
}

constexpr L scale = 180000000000000000LL, Q = 100000000;
// Matrix entries have denominator scale, tangent coordinates denominator Q.
// Products in the proof have common denominator scale * Q^2.
extern "C" L check(int n, int m, const int *rows, const L *g, const L *resid,
                   const int *vectors, int a, int b, int t) {
    vector<int> lookup(n,-1);
    vector<vector<pair<int,int>>> sparse(m);
    for (int i=0; i<m; ++i) {
        lookup[rows[i]]=i;
        for (int j=0; j<n; ++j) if (vectors[i*n+j])
            sparse[i].emplace_back(j,vectors[i*n+j]);
    }
    vector<I> block(m*m), inner(m*m), y(n);
    I best=I(scale)*Q*Q;
    for (int i=0; i<m; ++i) {
        fill(y.begin(),y.end(),I(0));
        for (auto [k,z] : sparse[i]) {
            auto p=g+n*k;
            for (int j=0; j<n; ++j) y[j]+=I(z)*p[j];
        }
        for (int j=0; j<=i; ++j) {
            I dot=0;
            for (auto [k,z] : sparse[j]) dot+=y[k]*z;
            inner[i*m+j]=dot;
        }
        for (int j=0; j<n; ++j) {
            int k=lookup[j];
            // a,b in thousandths, signed multiplier t in millionths.
            I h=2*Q*y[j]-inner[i*m+i]
                +I(resid[rows[i]*n+j])*(k<0?2:1)*a*(Q*Q/1000)
                +I(scale)*t*((k<0?0:1000)-(t<0?a:b))*(Q*Q/1000000000);
            if (k<0) best=min(best,2*h);
            else block[i*m+k]=h;
        }
    }
    for (int i=0; i<m; ++i) for (int j=0; j<=i; ++j) {
        I dist=inner[i*m+i]+inner[j*m+j]-2*inner[i*m+j];
        if (dist<0) return -1;
        // Rounding the variance bonus down is conservative.
        best=min(best,block[i*m+j]+block[j*m+i]+(dist/b)*1000);
    }
    if (best<=0) return 0;
    return L(best/(I(2)*scale*(Q*Q/1000000000000LL)));
}
