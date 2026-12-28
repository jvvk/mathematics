/* Periodic tilings of the plane by a 5-cell animal (translations + 90-degree rotations; reflections optional).
 *
 * For every 5-cell animal up to the dihedral group with bounding box w x h (1 <= w <= maxw, 1 <= h <= maxh),
 * search tori Z^2/L for L in Hermite normal form <(p,0),(s,q)>, 0 <= s < p, area p*q = 5k, k = 1..maxk,
 * in order of area. A tiling of the torus lifts to a periodic tiling of the plane.
 * Exact cover by Knuth's dancing links, with a node cap per torus (an animal without a tiling
 * is reported with capped=1 if some search for it was cut short, and is then inconclusive, not a failure).
 *
 * usage: tile_dump maxw maxh maxk reflect(0|1) [cap]
 * output: per tiled animal a line "T cells | p q s | placed cells"; per animal that is NOT tiled: "FAIL cells... (capped=c)"; per box a summary line with a histogram of
 *         the smallest tiling area found. Every tiling found is re-checked by check_tiling() before it counts.
 * build:  cc -O2 -o tile_dump tile_dump.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NC 5
#define MAXN 400          /* max torus cells */
#define MAXROWS (8 * MAXN)
#define MAXNODES (MAXROWS * NC + MAXN + 1)

typedef struct { int x, y; } pt;

/* ---------- dancing links ---------- */
static int L[MAXNODES], R[MAXNODES], U[MAXNODES], D[MAXNODES], C[MAXNODES], S[MAXN + 1], ROW[MAXNODES];
static int nnodes, ncols;
static long long budget;
static int sol[MAXN], solLen, capped;

static void dlx_init(int n) {
    ncols = n;
    for (int i = 0; i <= n; i++) {
        L[i] = i - 1; R[i] = i + 1; U[i] = D[i] = i; C[i] = i; S[i] = 0;
    }
    L[0] = n; R[n] = 0;
    nnodes = n + 1;
}
static void dlx_row(const int *cols, int k, int rowid) {
    int first = -1;
    for (int j = 0; j < k; j++) {
        int c = cols[j] + 1, x = nnodes++;
        C[x] = c; ROW[x] = rowid;
        U[x] = U[c]; D[x] = c; D[U[c]] = x; U[c] = x; S[c]++;
        if (first < 0) { first = x; L[x] = R[x] = x; }
        else { L[x] = L[first]; R[x] = first; R[L[first]] = x; L[first] = x; }
    }
}
static void cover(int c) {
    L[R[c]] = L[c]; R[L[c]] = R[c];
    for (int i = D[c]; i != c; i = D[i])
        for (int j = R[i]; j != i; j = R[j]) { U[D[j]] = U[j]; D[U[j]] = D[j]; S[C[j]]--; }
}
static void uncover(int c) {
    for (int i = U[c]; i != c; i = U[i])
        for (int j = L[i]; j != i; j = L[j]) { S[C[j]]++; U[D[j]] = j; D[U[j]] = j; }
    L[R[c]] = c; R[L[c]] = c;
}
static int search(int depth) {
    if (R[0] == 0) { solLen = depth; return 1; }
    if (--budget < 0) { capped = 1; return 0; }
    int c = R[0];
    for (int j = R[c]; j != 0; j = R[j]) if (S[j] < S[c]) c = j;
    if (S[c] == 0) return 0;
    cover(c);
    for (int r = D[c]; r != c; r = D[r]) {
        sol[depth] = ROW[r];
        for (int j = R[r]; j != r; j = R[j]) cover(C[j]);
        if (search(depth + 1)) return 1;
        for (int j = L[r]; j != r; j = L[j]) uncover(C[j]);
        if (capped) break;
    }
    uncover(c);
    return 0;
}

/* ---------- geometry ---------- */
static int p_, q_, s_;
static int cell_index(int x, int y) {
    int yr = ((y % q_) + q_) % q_;
    int t = (y - yr) / q_;
    int xr = (((x - t * s_) % p_) + p_) % p_;
    return yr * p_ + xr;
}
static void sym(const pt *a, pt *b, int k) {
    for (int i = 0; i < NC; i++) {
        int x = a[i].x, y = a[i].y, nx, ny;
        switch (k & 3) { case 0: nx = x; ny = y; break; case 1: nx = -y; ny = x; break;
                         case 2: nx = -x; ny = -y; break; default: nx = y; ny = -x; }
        if (k & 4) nx = -nx;
        b[i].x = nx; b[i].y = ny;
    }
}
static int cmp_pt(const void *a, const void *b) {
    const pt *u = a, *v = b;
    return u->x != v->x ? u->x - v->x : u->y - v->y;
}
static void normalise(pt *a) {
    int mx = a[0].x, my = a[0].y;
    for (int i = 1; i < NC; i++) { if (a[i].x < mx) mx = a[i].x; if (a[i].y < my) my = a[i].y; }
    for (int i = 0; i < NC; i++) { a[i].x -= mx; a[i].y -= my; }
    qsort(a, NC, sizeof(pt), cmp_pt);
}
static int is_canonical(const pt *a) {
    pt b[NC];
    for (int k = 1; k < 8; k++) {
        sym(a, b, k); normalise(b);
        for (int i = 0; i < NC; i++) {
            int c = cmp_pt(&b[i], &a[i]);
            if (c < 0) return 0;
            if (c > 0) break;
        }
    }
    return 1;
}

/* rows: orientation o, translation (i,j); row id encodes both */
static pt orient[8][NC];
static int norient;
static int rowcells[MAXROWS][NC];
static int rowinfo[MAXROWS][3]; /* orientation, i, j */

static int check_tiling(int n) {
    static int seen[MAXN];
    memset(seen, 0, sizeof(int) * n);
    for (int k = 0; k < solLen; k++)
        for (int j = 0; j < NC; j++) {
            int c = rowcells[sol[k]][j];
            if (c < 0 || c >= n || seen[c]) return 0;
            seen[c] = 1;
        }
    for (int c = 0; c < n; c++) if (!seen[c]) return 0;
    return 1;
}

/* returns 1 if tiled; sets *anycap if some torus search was capped */
static int try_torus(int p, int q, int s, long long cap, int *anycap) {
    p_ = p; q_ = q; s_ = s;
    int n = p * q, nrows = 0;
    dlx_init(n);
    for (int o = 0; o < norient; o++)
        for (int j = 0; j < q; j++)
            for (int i = 0; i < p; i++) {
                int cols[NC], ok = 1;
                for (int t = 0; t < NC && ok; t++) {
                    cols[t] = cell_index(orient[o][t].x + i, orient[o][t].y + j);
                    for (int u = 0; u < t; u++) if (cols[u] == cols[t]) { ok = 0; break; }
                }
                if (!ok) continue;
                memcpy(rowcells[nrows], cols, sizeof cols);
                rowinfo[nrows][0] = o; rowinfo[nrows][1] = i; rowinfo[nrows][2] = j;
                dlx_row(cols, NC, nrows);
                nrows++;
            }
    budget = cap; capped = 0;
    int r = search(0);
    if (capped) *anycap = 1;
    if (r && !check_tiling(n)) { fprintf(stderr, "BUG: invalid tiling\n"); exit(2); }
    return r;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: tile_dump maxw maxh maxk reflect [cap]\n"); return 1; }
    int maxw = atoi(argv[1]), maxh = atoi(argv[2]), maxk = atoi(argv[3]), refl = atoi(argv[4]);
    long long cap = argc > 5 ? atoll(argv[5]) : 2000000;
    if (5 * maxk > MAXN) { fprintf(stderr, "maxk too large\n"); return 1; }
    for (int w = 1; w <= maxw; w++)
        for (int h = 1; h <= maxh; h++) {
            int nb = w * h;
            if (nb < NC) continue;
            long long total = 0, fails = 0, cappedfails = 0, hist[81] = {0};
            int idx[NC];
            for (int i = 0; i < NC; i++) idx[i] = i;
            while (1) {
                pt a[NC];
                int minx = 1 << 30, maxx = -1, miny = 1 << 30, maxy = -1;
                for (int i = 0; i < NC; i++) {
                    a[i].x = idx[i] % w; a[i].y = idx[i] / w;
                    if (a[i].x < minx) minx = a[i].x; if (a[i].x > maxx) maxx = a[i].x;
                    if (a[i].y < miny) miny = a[i].y; if (a[i].y > maxy) maxy = a[i].y;
                }
                if (minx == 0 && miny == 0 && maxx == w - 1 && maxy == h - 1) {
                    normalise(a);
                    if (is_canonical(a)) {
                        total++;
                        /* distinct orientations */
                        norient = 0;
                        /* refl: -1 translations only (control mode), 0 rotations, 1 rotations + reflections */
                        for (int k = 0; k < (refl < 0 ? 1 : refl ? 8 : 4); k++) {
                            pt b[NC]; sym(a, b, k); normalise(b);
                            int dup = 0;
                            for (int o = 0; o < norient && !dup; o++)
                                if (!memcmp(orient[o], b, sizeof b)) dup = 1;
                            if (!dup) memcpy(orient[norient++], b, sizeof b);
                        }
                        int found = 0, anycap = 0;
                        for (int k = 1; k <= maxk && !found; k++) {
                            int area = 5 * k;
                            for (int p = 1; p <= area && !found; p++) {
                                if (area % p) continue;
                                int q = area / p;
                                for (int s = 0; s < p && !found; s++)
                                    if (try_torus(p, q, s, cap, &anycap)) {
                                        found = 1; hist[k < 80 ? k : 80]++;
                                        /* dump: animal, lattice, placements as plane cells */
                                        printf("T");
                                        for (int t = 0; t < NC; t++) printf(" %d %d", a[t].x, a[t].y);
                                        printf(" | %d %d %d |", p, q, s);
                                        for (int u = 0; u < solLen; u++) {
                                            int *ri = rowinfo[sol[u]];
                                            for (int t = 0; t < NC; t++)
                                                printf(" %d %d", orient[ri[0]][t].x + ri[1], orient[ri[0]][t].y + ri[2]);
                                        }
                                        printf("\n");
                                    }
                            }
                        }
                        if (!found) {
                            fails++;
                            if (anycap) cappedfails++;
                            printf("FAIL box %dx%d cells", w, h);
                            for (int i = 0; i < NC; i++) printf(" (%d,%d)", a[i].x, a[i].y);
                            printf(" capped=%d\n", anycap);
                        }
                    }
                }
                /* next combination */
                int i = NC - 1;
                while (i >= 0 && idx[i] == nb - NC + i) i--;
                if (i < 0) break;
                idx[i]++;
                for (int j = i + 1; j < NC; j++) idx[j] = idx[j - 1] + 1;
            }
            if (total) {
                printf("BOX %dx%d animals=%lld untiled=%lld (of these inconclusive %lld) minarea5k:", w, h, total, fails, cappedfails);
                for (int k = 1; k <= 80; k++) if (hist[k]) printf(" k%d=%lld", k, hist[k]);
                printf("\n");
                fflush(stdout);
            }
        }
    return 0;
}
