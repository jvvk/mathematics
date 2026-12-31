/* Claude independent modular energy test for k parts using a divisor m of k (no code shared with subenergy.cpp/crt.cpp).
 * s_i = g_i mod m with g from G = e P^* / ((1-x) P) (see energy.c). Parseval with k parts: mean f_k(g_i mod k) <= k-1,
 * and f_k(j) >= b(k-b), b = distance of (j mod m) to the nearest multiple of m. Excluded if mean b(k-b) > k-1.
 * Usage: energy_mod m k < polys */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    int M = atoi(argv[1]), K = atoi(argv[2]);
    char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        int a[40], d = -1; char *p = line, *q;
        for (;;) { long v = strtol(p, &q, 10); if (q == p) break; a[++d] = (int)v; p = q; }
        if (d < 1) continue;
        int e = a[d], am[40];
        for (int j = 0; j <= d; j++) am[j] = ((a[j] % M) + M) % M;
        long long g[40];
        for (int i = 0; i < d; i++) {
            long long r = 0; for (int t = 0; t <= i; t++) r += (long long)e * a[d - t];
            for (int j = 1; j <= i; j++) r -= (long long)a[j] * g[i - j];
            g[i] = r;
        }
        int c = 0; for (int j = 0; j <= d; j++) c += a[j]; c = (((e * c) % M) + M) % M;
        int cost[64]; for (int r = 0; r < M; r++) { int b = r < M - r ? r : M - r; cost[r] = b * (K - b); }
        int init[40], st[40];
        for (int i = 0; i < d; i++) init[i] = st[i] = (int)(((g[i] % M) + M) % M);
        int h = 0; unsigned long long L = 0, sum = 0;
        for (;;) {
            sum += cost[st[h]];
            int nx = c; for (int j = 1; j <= d; j++) nx -= am[j] * st[(h + d - j) % d];
            nx %= M; if (nx < 0) nx += M;
            st[h] = nx; h = (h + 1) % d; L++;
            if (st[h] == init[0]) { int same = 1; for (int k = 0; k < d && same; k++) if (st[(h + k) % d] != init[k]) same = 0; if (same) break; }
            if (L > 200000000000ULL) { printf("CAP\n"); return 1; }
        }
        for (int j = 0; j <= d; j++) printf("%d ", a[j]);
        printf("%llu %llu %s\n", L, sum, sum > (unsigned long long)(K - 1) * L ? "excluded" : "PASS");
    }
    return 0;
}
