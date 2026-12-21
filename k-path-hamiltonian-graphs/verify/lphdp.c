/* lphdp.c: exact l-path-Hamiltonicity for every l by subset dynamic programming (n <= 23).
 *
 * H[S][v] = bitmask of vertices u such that G has a path from u to v with vertex set exactly S.
 * A path with vertex set S and ends u != v lies on a Hamiltonian cycle iff
 *   |S| = n and uv is an edge, or |S| < n and G has a v-u path with vertex set (V \ S) + {u, v},
 * i.e. u is in H[(V \ S) | {u,v}][v]. This depends only on (S, u, v), not on the order inside S.
 * l = 1: every vertex lies on an HC iff G is Hamiltonian.
 *
 * Reads graph6 on stdin. Output per graph:
 *   <g6> n=.. ham=0/1 PH=<l list> he=.. E=<l list: every l-path open at both ends>
 *        DC=<l list: some l-path closed at both ends> [GAP k=..]  [WEAKGAP k=..]
 * GAP k: G Hamiltonian, k-PH but not (k-1)-PH (a counterexample to Zhang's Problem 3.1).
 * WEAKGAP k: k <= n-1, some k-path exists, E_k holds and DC_{k-1} holds (a counterexample to Claim W).
 * Flags: -q print only graphs with GAP or WEAKGAP; summary counts go to stderr.
 * Test hooks (validate the GAP / WEAKGAP triggers, which no real graph has fired):
 *   env LPH_DROP=L    pretend G is not L-PH;   env LPH_PLANT_DC=L   pretend some L-path is doubly closed.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint32_t set_t;
static int n;
static set_t adj[32];
static set_t *H; /* H[S * n + v] */
static size_t Hcap;

static int parse_g6(const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    if (p[0] < 63 || p[0] > 63 + 62) return -1;
    n = p[0] - 63; p++;
    if (n < 1 || n > 23) return -1;
    memset(adj, 0, sizeof adj);
    int k = 0, bit = 0, c = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit == 0) { if (p[k] < 63 || p[k] > 126) return -1; c = p[k++] - 63; bit = 6; }
            bit--;
            if ((c >> bit) & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
    if (p[k] != 0) return -1;                     /* trailing characters */
    if (bit > 0 && (c & ((1 << bit) - 1))) return -1; /* nonzero padding bits */
    return n;
}

static void build(void) {
    size_t need = ((size_t)1 << n) * n;
    if (need > Hcap) { free(H); H = malloc(need * sizeof *H); Hcap = need; if (!H) { perror("malloc"); exit(3); } }
    memset(H, 0, need * sizeof *H);
    set_t full = (1u << n) - 1;
    for (set_t S = 1; S <= full; S++) {
        if ((S & (S - 1)) == 0) { int v = __builtin_ctz(S); H[S * n + v] = S; continue; }
        set_t r = S;
        while (r) {
            int v = __builtin_ctz(r); r &= r - 1;
            set_t S0 = S & ~(1u << v), acc = 0, c = adj[v] & S0;
            while (c) { int w = __builtin_ctz(c); c &= c - 1; acc |= H[(size_t)S0 * n + w]; }
            H[(size_t)S * n + v] = acc;
        }
    }
}

int main(int argc, char **argv) {
    int quiet = argc > 1 && strcmp(argv[1], "-q") == 0;
    int drop = getenv("LPH_DROP") ? atoi(getenv("LPH_DROP")) : 0;
    int plant = getenv("LPH_PLANT_DC") ? atoi(getenv("LPH_PLANT_DC")) : 0;
    char line[4096];
    long ng = 0, nham = 0, ngap = 0, nweak = 0, nbad = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        if (parse_g6(line) < 0) { fprintf(stderr, "bad or too large g6: %s\n", line); nbad++; continue; }
        ng++;
        build();
        set_t full = (1u << n) - 1;
        int exists[33] = {0}, anyclosed[33] = {0}, dc[33] = {0}, ph[33];
        for (int l = 0; l <= n; l++) ph[l] = 1;
        /* Hamiltonian: some v with a neighbour u in H[full][v] (n >= 3) */
        int ham = 0;
        if (n >= 3) for (int v = 0; v < n && !ham; v++) if (H[(size_t)full * n + v] & adj[v]) ham = 1;
        ph[1] = ham;
        for (set_t S = 1; S <= full; S++) {
            int l = __builtin_popcount(S);
            set_t closedS = 0; /* vertices of S with N(v) inside S */
            for (set_t r = S; r; r &= r - 1) { int v = __builtin_ctz(r); if ((adj[v] & ~S) == 0) closedS |= 1u << v; }
            for (set_t r = S; r; r &= r - 1) {
                int v = __builtin_ctz(r);
                set_t U = H[(size_t)S * n + v];
                if (!U) continue;
                exists[l] = 1;
                if (l == 1) { if (closedS) anyclosed[1] = dc[1] = 1; continue; }
                if (((closedS >> v) & 1) || (U & closedS)) anyclosed[l] = 1;
                if (((closedS >> v) & 1) && (U & closedS)) dc[l] = 1;
                if (!ph[l]) continue;
                /* every u in U must close up through V \ S */
                for (set_t q = U; q; q &= q - 1) {
                    int u = __builtin_ctz(q);
                    int ok;
                    if (l == n) ok = (adj[u] >> v) & 1;
                    else { set_t R = (full & ~S) | (1u << u) | (1u << v); ok = (H[(size_t)R * n + v] >> u) & 1; }
                    if (!ok) { ph[l] = 0; break; }
                }
            }
        }
        if (!ham) for (int l = 1; l <= n; l++) ph[l] = 0;
        if (drop >= 1 && drop <= n) ph[drop] = 0;
        if (plant >= 1 && plant <= n) dc[plant] = 1;
        if (ham) nham++;
        int he = 0; for (int l = 1; l <= n && ph[l]; l++) he = l;
        int gapk = 0, weakk = 0;
        if (ham) for (int k = 2; k <= n; k++) if (ph[k] && !ph[k - 1]) { gapk = k; break; }
        for (int k = 3; k <= n - 1; k++) if (exists[k] && !anyclosed[k] && dc[k - 1]) { weakk = k; break; }
        if (gapk) ngap++;
        if (weakk) nweak++;
        if (!quiet || gapk || weakk) {
            printf("%s n=%d ham=%d PH=", line, n, ham);
            for (int l = 1, f = 1; l <= n; l++) if (ph[l]) { printf(f ? "%d" : ",%d", l); f = 0; }
            printf(" he=%d E=", he);
            for (int l = 1, f = 1; l <= n; l++) if (exists[l] && !anyclosed[l]) { printf(f ? "%d" : ",%d", l); f = 0; }
            printf(" DC=");
            for (int l = 1, f = 1; l <= n; l++) if (dc[l]) { printf(f ? "%d" : ",%d", l); f = 0; }
            if (gapk) printf(" GAP k=%d", gapk);
            if (weakk) printf(" WEAKGAP k=%d", weakk);
            printf("\n");
            fflush(stdout);
        }
    }
    fprintf(stderr, "graphs=%ld hamiltonian=%ld gaps=%ld weakgaps=%ld bad=%ld\n", ng, nham, ngap, nweak, nbad);
    /* exit 0: no counterexample; 1: a counterexample (GAP or WEAKGAP); 2: malformed input; 3: out of memory */
    return nbad ? 2 : (ngap || nweak) ? 1 : 0;
}
