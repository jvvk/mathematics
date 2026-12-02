/* Certificate GENERATOR for coefficient positivity of G_{a,b} (Stembridge Q2.9, two-row slice).
 * Same proof system as codex_r1/finite_proof.py: nodes are N (all coefficients >= 0), F (cancellation flow:
 * each negative term absorbed by coordinatewise-larger positive terms), S j (binomial split on variable j into
 * children k = 0..max e_j). This program only SEARCHES; soundness rests on the separate verifiers.
 *
 *   gen a b root   <out>          decide the root node; print "S j m" (split var, max) or a whole certificate
 *   gen a b unit k <out>          certificate of child k of the root split
 *   gen a b full   <out>          whole certificate in one go (small n, for calibration)
 *
 * Output format (pre-order, text): "N" | "F m" then m lines "p q mass" | "S j" then children.
 * Term order inside a node: lexicographic on the exponent vector (removed variables are zeroed), as in Python.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef __int128 i128;
#define MAXV 64
typedef struct { uint8_t e[MAXV]; i128 c; } Term;

static int A, B, n, V;
static long long nodes = 0, flowleaves = 0, triples_total = 0;
static long long node_cap = 400000000LL;
static int heur = 0; /* 0: fewest children first, 1: most children first (Codex original) */
static FILE *out;
static long long binom_tab[16][16];

static void die(const char *m) { fprintf(stderr, "FATAL: %s\n", m); exit(2); }

static void pr128(FILE *f, i128 x) {
    char buf[64]; int i = 63; buf[i] = 0; int neg = x < 0; if (neg) x = -x;
    if (x == 0) buf[--i] = '0';
    while (x > 0) { buf[--i] = '0' + (int)(x % 10); x /= 10; }
    if (neg) buf[--i] = '-';
    fputs(buf + i, f);
}

static int cmpterm(const void *x, const void *y) { return memcmp(((const Term *)x)->e, ((const Term *)y)->e, V); }

/* sort, merge equal vectors, drop zero coefficients; returns new count */
static int simplify(Term *t, int m) {
    qsort(t, m, sizeof(Term), cmpterm);
    int w = 0;
    for (int i = 0; i < m;) {
        int j = i; i128 c = 0;
        while (j < m && memcmp(t[j].e, t[i].e, V) == 0) { c += t[j].c; j++; }
        if (c != 0) { t[w] = t[i]; t[w].c = c; w++; }
        i = j;
    }
    return w;
}

static int cycle_lengths(const int *p, int *len) {
    int seen[16] = {0}, k = 0;
    for (int i = 0; i < n; i++) if (!seen[i]) { int L = 0, j = i; while (!seen[j]) { seen[j] = 1; j = p[j]; L++; } len[k++] = L; }
    return k;
}

static Term *root_terms(int *count) {
    long long cap = 1; for (int i = 2; i <= n; i++) cap *= i;
    Term *t = malloc(sizeof(Term) * cap); int m = 0;
    int p[16]; for (int i = 0; i < n; i++) p[i] = i;
    /* iterate permutations (Heap's algorithm would also do; use next_permutation) */
    while (1) {
        int len[16], k = cycle_lengths(p, len); i128 c = 0;
        if (k == 1) c = -n;
        else if (k == 2 && ((len[0] == A && len[1] == B) || (len[0] == B && len[1] == A))) c = (i128)A * B;
        if (c) {
            memset(t[m].e, 0, MAXV); t[m].c = c;
            for (int kk = 1; kk < n; kk++) for (int l = 1; l < n; l++) {
                int N = 0; for (int i = kk; i < n; i++) if (p[i] >= l) N++;
                int h = n - kk - l; if (h < 0) h = 0;
                if (N < h) die("N < h");
                t[m].e[(kk - 1) * (n - 1) + (l - 1)] = (uint8_t)(N - h);
            }
            m++;
        }
        int i = n - 2; while (i >= 0 && p[i] > p[i + 1]) i--;
        if (i < 0) break;
        int j = n - 1; while (p[j] < p[i]) j--;
        int tmp = p[i]; p[i] = p[j]; p[j] = tmp;
        for (int a2 = i + 1, b2 = n - 1; a2 < b2; a2++, b2--) { tmp = p[a2]; p[a2] = p[b2]; p[b2] = tmp; }
    }
    *count = simplify(t, m);
    return t;
}

static int do_split(const Term *t, int m, int j, int k, Term *o) {
    int w = 0;
    for (int i = 0; i < m; i++) if (t[i].e[j] >= k) {
        o[w] = t[i]; o[w].c = t[i].c * binom_tab[t[i].e[j]][k]; o[w].e[j] = 0; w++;
    }
    return simplify(o, w);
}

/* ---------- Dinic max flow ---------- */
typedef struct { int to; long long cap; int rev; } Edge;
static Edge *E; static int *head_start, *deg_, *level_, *it_; static int ecount, gN;
static int *adj_idx; /* edges stored per node via CSR built after counting */

static int bfs(int s, int t_) {
    for (int i = 0; i < gN; i++) level_[i] = -1;
    int *q = malloc(sizeof(int) * gN), qh = 0, qt = 0; q[qt++] = s; level_[s] = 0;
    while (qh < qt) { int u = q[qh++]; for (int x = head_start[u]; x < head_start[u + 1]; x++) { Edge *ed = &E[adj_idx[x]]; if (ed->cap > 0 && level_[ed->to] < 0) { level_[ed->to] = level_[u] + 1; q[qt++] = ed->to; } } }
    free(q); return level_[t_] >= 0;
}
static long long dfs(int u, int t_, long long f) {
    if (u == t_) return f;
    for (; it_[u] < head_start[u + 1]; it_[u]++) {
        Edge *ed = &E[adj_idx[it_[u]]];
        if (ed->cap > 0 && level_[ed->to] == level_[u] + 1) {
            long long d = dfs(ed->to, t_, f < ed->cap ? f : ed->cap);
            if (d > 0) { ed->cap -= d; E[ed->rev].cap += d; return d; }
        }
    }
    return 0;
}

/* try a cancellation flow; on success write "F m" block and return 1 */
static int try_flow(const Term *t, int m) {
    int np = 0, nn = 0; i128 tot = 0;
    for (int i = 0; i < m; i++) { tot += t[i].c; if (t[i].c > 0) np++; else nn++; }
    if (nn == 0) return 0;
    if (tot < 0) return 0;
    int *P = malloc(sizeof(int) * np), *Nn = malloc(sizeof(int) * nn); np = nn = 0;
    for (int i = 0; i < m; i++) { if (t[i].c > 0) P[np++] = i; else Nn[nn++] = i; }
    for (int i = 0; i < m; i++) if (t[i].c > ((i128)1 << 60) || t[i].c < -((i128)1 << 60)) { free(P); free(Nn); return 0; }
    /* dominance pairs */
    long long cap_pairs = 30000000LL, npairs = 0, alloc = 1 << 16;
    int *pp = malloc(sizeof(int) * alloc), *pn = malloc(sizeof(int) * alloc);
    char *covered = calloc(nn, 1); int ok = 1;
    for (int a2 = 0; a2 < np && ok; a2++) for (int b2 = 0; b2 < nn; b2++) {
        const uint8_t *x = t[P[a2]].e, *y = t[Nn[b2]].e; int d = 1;
        for (int v = 0; v < V; v++) if (x[v] < y[v]) { d = 0; break; }
        if (d) {
            if (npairs == alloc) { alloc *= 2; pp = realloc(pp, sizeof(int) * alloc); pn = realloc(pn, sizeof(int) * alloc); }
            pp[npairs] = a2; pn[npairs] = b2; npairs++; covered[b2] = 1;
            if (npairs > cap_pairs) { ok = 0; break; }
        }
    }
    for (int b2 = 0; b2 < nn && ok; b2++) if (!covered[b2]) ok = 0;
    if (!ok) { free(P); free(Nn); free(pp); free(pn); free(covered); return 0; }
    long long demand = 0; for (int b2 = 0; b2 < nn; b2++) demand += (long long)(-t[Nn[b2]].c);
    gN = np + nn + 2; int S0 = np + nn, T0 = np + nn + 1;
    long long ne = 2 * (np + nn + npairs);
    E = malloc(sizeof(Edge) * ne); ecount = 0;
    int *from = malloc(sizeof(int) * ne);
    #define ADD(u, v, cp) do { E[ecount] = (Edge){v, cp, ecount + 1}; from[ecount] = u; ecount++; E[ecount] = (Edge){u, 0, ecount - 1}; from[ecount] = v; ecount++; } while (0)
    for (int a2 = 0; a2 < np; a2++) ADD(S0, a2, (long long)t[P[a2]].c);
    long long first_pair_edge = ecount;
    for (long long x = 0; x < npairs; x++) ADD(pp[x], np + pn[x], demand);
    for (int b2 = 0; b2 < nn; b2++) ADD(np + b2, T0, (long long)(-t[Nn[b2]].c));
    head_start = calloc(gN + 1, sizeof(int)); adj_idx = malloc(sizeof(int) * ecount);
    for (int x = 0; x < ecount; x++) head_start[from[x] + 1]++;
    for (int u = 0; u < gN; u++) head_start[u + 1] += head_start[u];
    int *fill = calloc(gN, sizeof(int));
    for (int x = 0; x < ecount; x++) adj_idx[head_start[from[x]] + fill[from[x]]++] = x;
    level_ = malloc(sizeof(int) * gN); it_ = malloc(sizeof(int) * gN);
    long long flow = 0;
    while (bfs(S0, T0)) { for (int u = 0; u < gN; u++) it_[u] = head_start[u]; long long f; while ((f = dfs(S0, T0, (long long)4e18)) > 0) flow += f; }
    int success = (flow == demand);
    if (success) {
        long long cnt = 0;
        for (long long x = 0; x < npairs; x++) { long long used = E[first_pair_edge + 2 * x + 1].cap; if (used > 0) cnt++; }
        fprintf(out, "F %lld\n", cnt);
        for (long long x = 0; x < npairs; x++) { long long used = E[first_pair_edge + 2 * x + 1].cap; if (used > 0) fprintf(out, "%d %d %lld\n", P[pp[x]], Nn[pn[x]], used); }
        flowleaves++; triples_total += cnt;
    }
    free(P); free(Nn); free(pp); free(pn); free(covered); free(E); free(from); free(head_start); free(adj_idx); free(fill); free(level_); free(it_);
    return success;
}

static int choose_var(const Term *t, int m, int *maxout) {
    int best = -1; long long bmax = 0; i128 bvar = 0;
    for (int j = 0; j < V; j++) {
        long long mx = 0; i128 s = 0, s2 = 0;
        for (int i = 0; i < m; i++) { int v = t[i].e[j]; if (v > mx) mx = v; s += v; s2 += (i128)v * v; }
        if (mx == 0) continue;
        i128 var = (i128)m * s2 - s * s;
        /* score (-max, variance): prefer smaller max, then larger variance; ties -> smallest j */
        int better = heur == 0 ? (mx < bmax || (mx == bmax && var > bvar)) : (mx > bmax || (mx == bmax && var > bvar));
        if (best < 0 || better) { best = j; bmax = mx; bvar = var; }
    }
    *maxout = (int)bmax; return best;
}

static void generate(const Term *t, int m) {
    if (++nodes > node_cap) die("node cap");
    if (nodes % 1000000 == 0) { fprintf(stderr, "nodes %lld flowleaves %lld triples %lld\n", nodes, flowleaves, triples_total); fflush(out); }
    int allpos = 1; for (int i = 0; i < m; i++) if (t[i].c < 0) { allpos = 0; break; }
    if (allpos) { fputs("N\n", out); return; }
    if (try_flow(t, m)) return;
    i128 tot = 0; for (int i = 0; i < m; i++) tot += t[i].c;
    if (tot < 0) { fprintf(stderr, "NEGATIVE COEFFICIENT FOUND (sum of node coefficients < 0)\n"); exit(3); }
    int mx, j = choose_var(t, m, &mx);
    if (j < 0) die("no variable to split but negative terms remain");
    fprintf(out, "S %d\n", j);
    Term *o = malloc(sizeof(Term) * (m > 0 ? m : 1));
    for (int k = 0; k <= mx; k++) { int mm = do_split(t, m, j, k, o); generate(o, mm); }
    free(o);
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: gen a b root|full <out> | gen a b unit k <out>\n"); return 1; }
    if (getenv("HEUR")) heur = atoi(getenv("HEUR"));
    A = atoi(argv[1]); B = atoi(argv[2]); n = A + B; V = (n - 1) * (n - 1);
    if (!(A > B && B >= 2 && n <= 9)) die("need a > b >= 2, n <= 9");
    for (int i = 0; i < 16; i++) { binom_tab[i][0] = 1; for (int k = 1; k <= i; k++) binom_tab[i][k] = binom_tab[i - 1][k - 1] + (k <= i - 1 ? binom_tab[i - 1][k] : 0); }
    int m; Term *t = root_terms(&m);
    fprintf(stderr, "root terms %d\n", m);
    const char *mode = argv[3];
    if (!strcmp(mode, "full")) { out = fopen(argv[4], "w"); generate(t, m); }
    else if (!strcmp(mode, "root")) {
        out = fopen(argv[4], "w");
        int allpos = 1; for (int i = 0; i < m; i++) if (t[i].c < 0) allpos = 0;
        if (allpos || try_flow(t, m)) { fprintf(stderr, "root closed directly\n"); }
        else { int mx, j = choose_var(t, m, &mx); fprintf(out, "S %d\n", j); printf("SPLIT %d MAX %d\n", j, mx); }
    } else if (!strcmp(mode, "unit")) {
        int k = atoi(argv[4]); out = fopen(argv[5], "w");
        int mx, j = choose_var(t, m, &mx);
        Term *o = malloc(sizeof(Term) * m); int mm = do_split(t, m, j, k, o);
        generate(o, mm);
    } else die("mode");
    fclose(out);
    fprintf(stderr, "DONE nodes %lld flowleaves %lld triples %lld\n", nodes, flowleaves, triples_total);
    return 0;
}
