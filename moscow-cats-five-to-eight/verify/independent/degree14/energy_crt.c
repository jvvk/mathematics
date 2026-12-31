/* Claude independent m = 6 modular test (no code shared with crt.cpp). Sequences s mod 2 (period A) and s mod 3
 * (period B) are purely periodic; over lcm(A,B) each pair (i mod A, j mod B) with i = j mod g (g = gcd) occurs exactly
 * once (CRT), so the count of indices with (s mod 2, s mod 3) = (u, v) is sum_c n2[c][u] n3[c][v].
 * Cost b(k-b), b = distance of (s mod 6) to nearest multiple of 6. Excluded iff total > (k-1) lcm. Usage: energy_crt k */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static unsigned char *seq(const int *a, int d, int M, u64 *Lout) {
    int e = a[d], am[40]; long long g[40];
    for (int j = 0; j <= d; j++) am[j] = ((a[j] % M) + M) % M;
    for (int i = 0; i < d; i++) { long long r = 0; for (int t = 0; t <= i; t++) r += (long long)e * a[d - t];
        for (int j = 1; j <= i; j++) r -= (long long)a[j] * g[i - j]; g[i] = r; }
    int c = 0; for (int j = 0; j <= d; j++) c += a[j]; c = (((e * c) % M) + M) % M;
    u64 cap = 1; for (int i = 0; i < d; i++) cap *= M; cap += 2 * d + 2;
    unsigned char *s = malloc(cap + 2 * d + 2);
    for (int i = 0; i < d; i++) s[i] = (unsigned char)(((g[i] % M) + M) % M);
    u64 L = 0;
    for (u64 i = d;; i++) {
        int nx = c; for (int j = 1; j <= d; j++) nx -= am[j] * s[i - j];
        nx %= M; if (nx < 0) nx += M; s[i] = (unsigned char)nx;
        u64 st = i - d + 1; int same = 1;
        for (int k = 0; k < d && same; k++) if (s[st + k] != s[k]) same = 0;
        if (same) { L = st; break; }
        if (i > cap) { fprintf(stderr, "no return\n"); exit(1); }
    }
    *Lout = L; return s;
}
static u64 gcd(u64 x, u64 y) { while (y) { u64 t = x % y; x = y; y = t; } return x; }
int main(int argc, char **argv) {
    int K = atoi(argv[1]); char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        int a[40], d = -1; char *p = line, *q;
        for (;;) { long v = strtol(p, &q, 10); if (q == p) break; a[++d] = (int)v; p = q; }
        if (d < 1) continue;
        u64 A, B; unsigned char *s2 = seq(a, d, 2, &A), *s3 = seq(a, d, 3, &B);
        u64 G = gcd(A, B);
        u64 *n2 = calloc(G * 2, 8), *n3 = calloc(G * 3, 8);
        for (u64 i = 0; i < A; i++) n2[(i % G) * 2 + s2[i]]++;
        for (u64 j = 0; j < B; j++) n3[(j % G) * 3 + s3[j]]++;
        int cost[6]; for (int r = 0; r < 6; r++) { int b = r < 6 - r ? r : 6 - r; cost[r] = b * (K - b); }
        long double tot = 0, len = (long double)A / G * B;
        for (int u = 0; u < 2; u++) for (int v = 0; v < 3; v++) {
            int r = -1; for (int x = 0; x < 6; x++) if (x % 2 == u && x % 3 == v) r = x;
            long double cnt = 0; for (u64 c = 0; c < G; c++) cnt += (long double)n2[c * 2 + u] * n3[c * 3 + v];
            tot += cnt * cost[r];
        }
        for (int j = 0; j <= d; j++) printf("%d ", a[j]);
        printf("A=%llu B=%llu mean=%.6Lf %s\n", A, B, tot / len, tot > (K - 1) * len ? "excluded" : "PASS");
        free(s2); free(s3); free(n2); free(n3);
    }
    return 0;
}
