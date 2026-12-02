/* INDEPENDENT verifier for streamed certificates (written separately from gen.c; shares no code).
 * Proves: every coefficient of G_{a,b}(q) = F_{a,b}(A(q)) / prod (1+q_kl)^{h_kl} is >= 0, where
 * A(q)_ij = prod_{1<=k<=i, 1<=l<=j} (1+q_kl) (0-based i, j), F = ab S_{a,b} - n C_n, h_kl = max(0, n-k-l).
 * A polynomial P = sum_t c_t prod_v (1+q_v)^{e_tv} is certified by:
 *   N      : all c_t >= 0
 *   F m    : m triples (p, q, mass): c_p > 0, c_q < 0, e_p >= e_q coordinatewise, sum mass over q = -c_q exactly,
 *            sum mass out of p <= c_p  (then P = rest + sum mass ((1+q)^{e_p} - (1+q)^{e_q}), all >= 0)
 *   S j    : children k = 0..max_t e_tj, child k certifies sum_t c_t binom(e_tj, k) prod_{v != j} (...)
 *            (the coefficient of q_j^k), so P >= 0 coefficientwise iff every child is.
 * Terms in a node are ordered lexicographically by exponent vector (zeroed for split variables), duplicates merged,
 * zero coefficients dropped.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef __int128 Z;
#define W 64
typedef struct { unsigned char x[W]; Z c; } T;
static int na, nb, nn, nv; static FILE *in; static long long cnt[4];
static Z C[20][20];

static void fail(const char *why) { printf("REJECTED: %s\n", why); exit(1); }
static int lex(const void *a, const void *b) { return memcmp(((T *)a)->x, ((T *)b)->x, nv); }
static int canon(T *t, int m) {
    qsort(t, m, sizeof(T), lex); int k = 0;
    for (int i = 0; i < m; i++) {
        if (k > 0 && memcmp(t[k - 1].x, t[i].x, nv) == 0) t[k - 1].c += t[i].c;
        else t[k++] = t[i];
    }
    int r = 0; for (int i = 0; i < k; i++) if (t[i].c != 0) t[r++] = t[i];
    return r;
}
/* recursive permutation enumeration */
static T *R; static int rm; static int perm[16], used[16];
static void emit(void) {
    int vis[16] = {0}, cyc = 0, l1 = 0, l2 = 0;
    for (int s = 0; s < nn; s++) if (!vis[s]) { int L = 0, u = s; do { vis[u] = 1; u = perm[u]; L++; } while (u != s); cyc++; if (cyc == 1) l1 = L; else l2 = L; }
    Z c = 0;
    if (cyc == 1) c = -(Z)nn;
    if (cyc == 2 && ((l1 == na && l2 == nb) || (l1 == nb && l2 == na))) c = (Z)na * nb;
    if (!c) return;
    T t; memset(&t, 0, sizeof t); t.c = c;
    for (int k = 1; k < nn; k++) for (int l = 1; l < nn; l++) {
        int N = 0; for (int i = k; i < nn; i++) N += perm[i] >= l;
        int h = nn - k - l > 0 ? nn - k - l : 0;
        if (N < h) fail("exponent below h");
        t.x[(k - 1) * (nn - 1) + l - 1] = (unsigned char)(N - h);
    }
    R[rm++] = t;
}
static void rec(int i) { if (i == nn) { emit(); return; } for (int v = 0; v < nn; v++) if (!used[v]) { used[v] = 1; perm[i] = v; rec(i + 1); used[v] = 0; } }

static char line[256];
static int next_line(void) { while (fgets(line, sizeof line, in)) { if (line[0] != '\n') return 1; } return 0; }
static Z parse(const char *s) { Z v = 0; int neg = 0; if (*s == '-') { neg = 1; s++; } while (*s >= '0' && *s <= '9') v = v * 10 + (*s++ - '0'); return neg ? -v : v; }

static void check(T *t, int m) {
    if (!next_line()) fail("truncated certificate");
    if (line[0] == 'N') { for (int i = 0; i < m; i++) if (t[i].c < 0) fail("N node with negative coefficient"); cnt[0]++; return; }
    if (line[0] == 'F') {
        long long k = atoll(line + 2);
        Z *out = calloc(m ? m : 1, sizeof(Z)), *got = calloc(m ? m : 1, sizeof(Z));
        for (long long r = 0; r < k; r++) {
            if (!next_line()) fail("truncated flow");
            char *s = line; long p = strtol(s, &s, 10); long q = strtol(s, &s, 10); while (*s == ' ') s++; Z mass = parse(s);
            if (p < 0 || p >= m || q < 0 || q >= m) fail("index out of range");
            if (mass <= 0) fail("nonpositive mass");
            if (!(t[p].c > 0 && t[q].c < 0)) fail("wrong signs in triple");
            for (int v = 0; v < nv; v++) if (t[p].x[v] < t[q].x[v]) fail("positive term does not dominate");
            out[p] += mass; got[q] += mass;
        }
        for (int i = 0; i < m; i++) {
            if (t[i].c > 0 && out[i] > t[i].c) fail("positive term over-used");
            if (t[i].c < 0 && got[i] != -t[i].c) fail("negative term not exactly cancelled");
        }
        free(out); free(got); cnt[1]++; return;
    }
    if (line[0] == 'S') {
        int j = atoi(line + 2); if (j < 0 || j >= nv) fail("bad split variable");
        int mx = 0; for (int i = 0; i < m; i++) if (t[i].x[j] > mx) mx = t[i].x[j];
        T *ch = malloc(sizeof(T) * (m ? m : 1));
        for (int k = 0; k <= mx; k++) {
            int w = 0;
            for (int i = 0; i < m; i++) if (t[i].x[j] >= k) { ch[w] = t[i]; ch[w].c = t[i].c * C[t[i].x[j]][k]; ch[w].x[j] = 0; w++; }
            check(ch, canon(ch, w));
        }
        free(ch); cnt[2]++; return;
    }
    fail("unknown node type");
}
int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "verify a b cert\n"); return 2; }
    na = atoi(argv[1]); nb = atoi(argv[2]); nn = na + nb; nv = (nn - 1) * (nn - 1);
    if (!(na > nb && nb >= 2 && nn <= 9)) fail("shape");
    for (int i = 0; i < 20; i++) for (int k = 0; k < 20; k++) C[i][k] = k == 0 ? 1 : (i == 0 ? 0 : C[i - 1][k - 1] + C[i - 1][k]);
    long long f = 1; for (int i = 2; i <= nn; i++) f *= i;
    R = malloc(sizeof(T) * f); rec(0); rm = canon(R, rm);
    in = fopen(argv[3], "r"); if (!in) fail("cannot open");
    check(R, rm);
    if (next_line()) fail("trailing data");
    printf("VERIFIED (independent C): all coefficients of G_(%d,%d) are nonnegative; N %lld F %lld S %lld\n", na, nb, cnt[0], cnt[1], cnt[2]);
    return 0;
}
