// Exact cover by dancing links (Knuth, Algorithm X), choosing the row with fewest live columns.
// Input on stdin: "nrows ncols", then for each column: its size followed by its row indices (0-based).
// Here the exact-cover "items" are the rows (line orbits) and the "options" are the columns (plane orbits).
// Args: [limit]  stop after this many covers (default 1; 0 = count all).
// Output: "covers C nodes N complete 0|1" (complete = 1 if the search space was exhausted).
#include <cstdio>
#include <cstdlib>
#include <vector>

static std::vector<int> L, R, U, D, C, S;
static long long nodes = 0, covers = 0, limit = 1;
static bool stopped = false;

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
static void search() {
    nodes++;
    if (R[0] == 0) { covers++; if (limit && covers >= limit) stopped = true; return; }
    int c = R[0];
    for (int j = R[0]; j != 0; j = R[j]) if (S[j] < S[c]) c = j;
    if (S[c] == 0) return;
    cover(c);
    for (int r = D[c]; r != c && !stopped; r = D[r]) {
        for (int j = R[r]; j != r; j = R[j]) cover(C[j]);
        search();
        for (int j = L[r]; j != r; j = L[j]) uncover(C[j]);
    }
    uncover(c);
}

int main(int argc, char** argv) {
    if (argc > 1) limit = atoll(argv[1]);
    int n, m;
    if (scanf("%d %d", &n, &m) != 2) { puts("CHECK FAILED: header"); return 1; }
    // headers 1..n, header 0 is the root
    L.resize(n + 1); R.resize(n + 1); U.resize(n + 1); D.resize(n + 1); C.resize(n + 1); S.assign(n + 1, 0);
    for (int i = 0; i <= n; i++) { L[i] = i ? i - 1 : n; R[i] = i < n ? i + 1 : 0; U[i] = D[i] = C[i] = i; }
    for (int k = 0; k < m; k++) {
        int sz; if (scanf("%d", &sz) != 1) { puts("CHECK FAILED: column"); return 1; }
        int first = -1;
        std::vector<char> seen(n, 0);
        for (int t = 0; t < sz; t++) {
            int r; if (scanf("%d", &r) != 1 || r < 0 || r >= n || seen[r]) { puts("CHECK FAILED: entry"); return 1; }
            seen[r] = 1;
            int h = r + 1, x = (int)L.size();
            L.push_back(x); R.push_back(x); C.push_back(h);
            U.push_back(U[h]); D.push_back(h); D[U[h]] = x; U[h] = x; S[h]++;
            if (first < 0) first = x;
            else { L[x] = L[first]; R[x] = first; R[L[first]] = x; L[first] = x; }
        }
    }
    search();
    printf("covers %lld nodes %lld complete %d\n", covers, nodes, stopped ? 0 : 1);
    return 0;
}
