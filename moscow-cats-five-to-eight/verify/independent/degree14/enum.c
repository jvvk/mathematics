/* Claude independent enumerator for Moscow cats round 4 (shares no code with Codex's search.cpp).
 *
 * Enumerates integer P = 1 + a_1 x + ... + a_{d-1} x^{d-1} + e x^d (e = +-1) that can have all roots z in the
 * closed annulus 1/R <= |z| <= R, R = 500/399. Pruning uses only facts re-derived by hand:
 *  (1) t_i = sum z^-i, u_i = sum z^i are integers with |t_i|, |u_i| <= d R^i (Newton's identities);
 *  (2) Toeplitz matrices (A_|i-j|), (B_|i-j|) with A_0 = B_0 = d, A_i = p_i t_i - h_i u_i, B_i = p_i u_i - h_i t_i,
 *      p_i = 2R^{3i}/(R^{4i}-1), h_i = 2R^i/(R^{4i}-1), are PSD (harmonic minimum principle).
 * PSD is tested by long-double Cholesky of M + delta I (delta = 1e-7); a PSD M never fails this, so the test only
 * prunes impossible branches. Leaves are filtered by (1) for i <= 60 and printed; filter.py does the rest.
 * Usage: enum d a1  (fixes a_1 = a1 so runs can be split and checkpointed). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

typedef long long ll;
typedef long double ld;
#define MAXI 61
static int d, e, a[32];
static ll t[MAXI], u[MAXI], bnd[MAXI];
static ld pp[MAXI], hh[MAXI];
static ll leaves = 0, nodes = 0;

/* Newton: t_n = -sum_{i=1}^{n-1} a_i t_{n-i} - n a_n (a_n = 0 for n > d), for power sums of 1/z where
 * 1/z are roots of the reversed polynomial x^d P(1/x) = e + ... + a_1 x^{d-1} + x^d? We use the monic form:
 * roots w of P satisfy sum_{k} a_k w^k = 0; dividing by w^d: sum_k a_k (1/w)^{d-k} = 0; monic in 1/w after
 * dividing by a_0 = 1: polynomial in y = 1/w is y^d + a_1 y^{d-1} + ... + a_d, so with c_i = a_i,
 * t_n + c_1 t_{n-1} + ... + c_{n-1} t_1 + n c_n = 0. For u (powers of w): monic is w^d + (a_{d-1}/e) w^{d-1} + ...
 * + (a_0/e), coefficients c'_i = a_{d-i}/e = e a_{d-i}. */
static ll newt_t(int n) {
    ll s = 0;
    for (int i = 1; i < n && i <= d; i++) s -= (ll)a[i] * t[n - i];
    if (n <= d) s -= (ll)n * a[n];
    return s;
}
static ll newt_u(int n) {
    ll s = 0;
    for (int i = 1; i < n && i <= d; i++) s -= (ll)e * a[d - i] * u[n - i];
    if (n <= d) s -= (ll)n * e * a[d - n];
    return s;
}

static int psd(int n, int which) { /* Toeplitz of size n+1 from moments 0..n */
    ld M[16][16], L[16][16], r[16];
    r[0] = d;
    for (int i = 1; i <= n; i++)
        r[i] = which == 0 ? pp[i] * t[i] - hh[i] * u[i] : pp[i] * u[i] - hh[i] * t[i];
    for (int i = 0; i <= n; i++)
        for (int j = 0; j <= n; j++) M[i][j] = r[abs(i - j)] + (i == j ? 1e-7L : 0);
    for (int i = 0; i <= n; i++) {
        for (int j = 0; j <= i; j++) {
            ld s = M[i][j];
            for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
            if (i == j) {
                if (s <= 0) return 0;
                L[i][i] = sqrtl(s);
            } else L[i][j] = s / L[j][j];
        }
    }
    return 1;
}


/* Exact Descartes test: Q(y) = sum a_i (8+y)^i (9+y)^(d-i) has a positive root iff P has a root in (8/9, 1)
 * (x = (8+y)/(9+y) maps y in (0,inf) onto (8/9,1)). Zero sign changes => no root there => drop. */
typedef __int128 i128;
static int descartes(void) {
    i128 Q[40] = {0};
    for (int i = 0; i <= d; i++) {
        if (!a[i]) continue;
        i128 c[40] = {0}; c[0] = a[i]; int deg = 0;
        for (int k = 0; k < i; k++) { for (int j = deg + 1; j >= 1; j--) c[j] = c[j] * 8 + c[j - 1]; c[0] *= 8; deg++; }
        for (int k = 0; k < d - i; k++) { for (int j = deg + 1; j >= 1; j--) c[j] = c[j] * 9 + c[j - 1]; c[0] *= 9; deg++; }
        for (int j = 0; j <= deg; j++) Q[j] += c[j];
    }
    int last = 0, ch = 0;
    for (int j = 0; j <= d; j++) { int sg = Q[j] > 0 ? 1 : Q[j] < 0 ? -1 : 0; if (sg) { if (last && sg != last) ch++; last = sg; } }
    return ch > 0;
}

static void leaf(void) {
    leaves++;
    for (int n = 1; n < MAXI; n++) {
        ll x = newt_t(n), y = newt_u(n);
        if (llabs(x) > bnd[n] || llabs(y) > bnd[n]) return;
        t[n] = x; u[n] = y;
    }
    if (d >= 2) { /* PSD up to size 12 at the leaf as a final cheap prune */
        int m = d < 11 ? d : 11;
        if (!psd(m, 0) || !psd(m, 1)) return;
    }
    if (!descartes()) return;
    for (int i = 0; i <= d; i++) printf("%d%c", a[i], i < d ? ' ' : '\n');
}

/* level n chooses a_n (from t_n) and a_{d-n} (from u_n). */
static void rec(int n) {
    nodes++;
    int m = d / 2;
    if (n > m) { leaf(); return; }
    
    ll s0 = 0, f0 = 0;
    for (int i = 1; i < n; i++) { s0 -= (ll)a[i] * t[n - i]; f0 -= (ll)e * a[d - i] * u[n - i]; }

    /* t_n = s0 - n a_n with |t_n| <= bnd[n] */
    ll lo = (ll)ceill((ld)(s0 - bnd[n]) / n), hi = (ll)floorl((ld)(s0 + bnd[n]) / n);
    for (ll an = lo; an <= hi; an++) {
        if (n == 1 && an != a[1]) continue; /* a_1 fixed by caller */
        ll tn = s0 - n * an;
        if (llabs(tn) > bnd[n]) continue;
        a[n] = (int)an; t[n] = tn;
        if (2 * n == d) {
            /* middle coefficient: a_{d-n} = a_n is the same coefficient */
            ll un = f0 - (ll)n * e * an;
            if (llabs(un) > bnd[n]) continue;
            u[n] = un;
            if (!psd(n, 0) || !psd(n, 1)) continue;
            rec(n + 1);
            continue;
        }
        /* u_n = f0 - n e a_{d-n} */
        ll lo2 = (ll)ceill((ld)(f0 - bnd[n]) / n), hi2 = (ll)floorl((ld)(f0 + bnd[n]) / n);
        for (ll k = lo2; k <= hi2; k++) { /* k = e a_{d-n} */
            ll un = f0 - n * k;
            if (llabs(un) > bnd[n]) continue;
            a[d - n] = (int)(e * k); u[n] = un;
            if (!psd(n, 0) || !psd(n, 1)) continue;
            rec(n + 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: enum d a1\n"); return 2; }
    d = atoi(argv[1]); int a1 = atoi(argv[2]);
    ld R = 500.0L / 399.0L;
    for (int i = 1; i < MAXI; i++) {
        bnd[i] = (ll)floorl(d * powl(R, i) + 1e-9L);
        ld Ri = powl(R, i);
        pp[i] = 2 * Ri * Ri * Ri / (Ri * Ri * Ri * Ri - 1);
        hh[i] = 2 * Ri / (Ri * Ri * Ri * Ri - 1);
    }
    for (e = -1; e <= 1; e += 2) {
        for (int i = 0; i <= d; i++) a[i] = 0;
        a[0] = 1; a[d] = e; a[1] = a1;
        if (d == 1) continue;
        rec(1);
    }
    fprintf(stderr, "d=%d a1=%d nodes=%lld leaves=%lld\n", d, a1, nodes, leaves);
    return 0;
}
