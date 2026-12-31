/* Claude independent nine-part energy test (no code shared with Codex's ene.cpp / quick.cpp).
 * For P = 1 + a_1 x + ... + e x^d, G = e P^* / ((1-x) P) has integer coefficients g_i with
 *   sum_{j=0}^{min(i,d)} a_j g_{i-j} = e sum_{t=0}^{min(i,d)} a_{d-t}   (P^* = x^d P(1/x)).
 * Mod 9 the state (g_i..g_{i+d-1}) evolves by an affine bijection (a_d = e is a unit), so s_i = g_i mod 9 is purely
 * periodic. Necessary condition (Parseval, ledger r3): mean over a period of s(9-s) <= 8.
 * Input lines: a_0 ... a_d. Output: coeffs period sum verdict (PASS if sum <= 8*period). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
    char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        int a[40], d = -1; char *p = line, *q;
        for (;;) { long v = strtol(p, &q, 10); if (q == p) break; a[++d] = (int)v; p = q; }
        if (d < 1) continue;
        int e = a[d];
        int am[40]; for (int j = 0; j <= d; j++) am[j] = ((a[j] % 9) + 9) % 9;
        long long g[40];
        for (int i = 0; i < d; i++) { /* initial values by exact integer division */
            long long r = 0; for (int t = 0; t <= i; t++) r += (long long)e * a[d - t];
            for (int j = 1; j <= i; j++) r -= (long long)a[j] * g[i - j];
            g[i] = r;
        }
        int c = 0; for (int j = 0; j <= d; j++) c += a[j]; c = (((e * c) % 9) + 9) % 9; /* e P(1) */
        unsigned char init[40], st[40];
        for (int i = 0; i < d; i++) init[i] = st[i] = (unsigned char)(((g[i] % 9) + 9) % 9);
        /* st is a circular buffer: st[(h + k) % d] = s_{i+k}, h = head */
        int h = 0; unsigned long long L = 0, sum = 0;
        const unsigned long long CAP = 4000000000000ULL;
        for (;;) {
            int s0 = st[h];
            sum += (unsigned long long)(s0 * (9 - s0));
            int nx = c; /* s_{i+d} = c - sum_{j=1}^d a_j s_{i+d-j} */
            for (int j = 1; j <= d; j++) nx -= am[j] * st[(h + d - j) % d];
            nx %= 9; if (nx < 0) nx += 9;
            st[h] = (unsigned char)nx; h = (h + 1) % d; L++;
            if (st[h] == init[0]) {
                int same = 1;
                for (int k = 0; k < d && same; k++) if (st[(h + k) % d] != init[k]) same = 0;
                if (same) break;
            }
            if (L > CAP) { fprintf(stderr, "CAP hit\n"); return 1; }
        }
        for (int j = 0; j <= d; j++) printf("%d ", a[j]);
        printf("%llu %llu %s\n", L, sum, sum <= 8 * L ? "PASS" : "excluded");
    }
    return 0;
}
