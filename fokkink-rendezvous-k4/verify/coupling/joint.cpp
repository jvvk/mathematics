// Uses the same bit-mask recursion and exact Gram routine as the first proof.
#include "../lower/verify.cpp"

// rows[i] is the base leaf of expanded row i. Original regular columns
// map to their own base leaf. The exceptional columns are the expanded rows.
extern "C" int64_t coupled(int n, int m, const int *rows, const int64_t *g,
                         const int64_t *resid, const int64_t *extra,
                         const int *vectors, int a, int b, int t) {
    vector<bool> exceptional(n,false);
    vector<vector<pair<int,int>>> sparse(m);
    vector<I> y(n), norm(m), pairSum(m*m);
    for (int i=0; i<m; ++i) {
        exceptional[rows[i]]=true;
        for (int j=0; j<n; ++j) if (vectors[i*n+j])
            sparse[i].emplace_back(j,vectors[i*n+j]);
    }
    I least = I(scale)*Q*Q;
    for (int i=0; i<m; ++i) {
        fill(y.begin(),y.end(),I(0));
        for (auto [k,z] : sparse[i]) {
            const L *p=g+n*k;
            for (int j=0; j<n; ++j) y[j]+=I(z)*p[j];
        }
        for (auto [k,z] : sparse[i]) norm[i]+=y[k]*z;
        for (int j=0; j<n+m; ++j) {
            if (j<n && exceptional[j]) continue;
            int col = j<n ? j : rows[j-n];
            I cost = I(resid[rows[i]*n+col])+extra[i*(n+m)+j];
            I h=2*Q*y[col]-norm[i]
                +cost*(j<n ? 2 : 1)*a*(Q*Q/1000)
                +I(scale)*t*((j<n ? 0 : 1000)-b)*(Q*Q/1000000000);
            if (j<n) {
                least=min(least,2*h);
            } else {
                int k=j-n;
                if (k>i) {
                    pairSum[i*m+k]=h;
                    continue;
                }
                I sum=h+(k==i ? h : pairSum[k*m+i]);
                // The variance term is nonnegative. Only compute it for
                // pairs which could lower the current running minimum.
                if (sum>=least) continue;
                I dot=0;
                for (auto [l,z] : sparse[k]) dot+=y[l]*z;
                I dist=norm[i]+norm[k]-2*dot;
                if (dist<0) return -1;
                least=min(least,sum+(dist/b)*1000);
            }
        }
    }
    if (least<=0) return 0;
    return L(least/(I(2)*scale*(Q*Q/1000000000000LL)));
}
