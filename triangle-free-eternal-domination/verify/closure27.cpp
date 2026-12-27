// Greatest family of k-sets of a graph that is closed under every attack (one guard moves), by repeated deletion.
//   closure27 k n u1 v1 u2 v2 ...     k guards on the graph with vertices 0..n-1 (n <= 27) and edges u1v1, u2v2, ...
// The family is nonempty exactly when k guards can defend the graph for ever.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Set = uint32_t;

int main(int argc, char **argv) {
    if (argc < 3 || argc % 2 == 0) { puts("usage: closure27 k n u1 v1 ..."); return 2; }
    const int k = atoi(argv[1]), n = atoi(argv[2]);
    if (n < 1 || n > 27 || k < 1 || k > n) { puts("k or n out of range"); return 2; }
    std::vector<Set> nb(n, 0);
    for (int a = 3; a < argc; a += 2) {
        int u = atoi(argv[a]), v = atoi(argv[a + 1]);
        if (u < 0 || v < 0 || u >= n || v >= n || u == v) { puts("bad edge"); return 2; }
        nb[u] |= Set(1) << v;
        nb[v] |= Set(1) << u;
    }
    const uint64_t all = (uint64_t(1) << n) - 1;
    std::vector<uint64_t> in((all >> 6) + 1, 0);
    std::vector<Set> family;
    auto has = [&](Set s) { return in[s >> 6] >> (s & 63) & 1; };
    for (uint64_t s = (uint64_t(1) << k) - 1; s <= all;) {
        family.push_back(Set(s));
        in[s >> 6] |= uint64_t(1) << (s & 63);
        uint64_t low = s & -s, high = s + low;
        s = (((high ^ s) >> 2) / low) | high;
    }
    printf("%zu sets of %d guards\n", family.size(), k);
    for (;;) {
        size_t before = family.size();
        auto survives = [&](Set s) {
            for (Set free = Set(all) & ~s; free; free &= free - 1) {
                Set v = free & -free;
                bool answered = false;
                for (Set g = nb[__builtin_ctz(free)] & s; g && !answered; g &= g - 1) answered = has((s & ~(g & -g)) | v);
                if (!answered) { in[s >> 6] &= ~(uint64_t(1) << (s & 63)); return false; }
            }
            return true;
        };
        family.erase(std::remove_if(family.begin(), family.end(), [&](Set s) { return !survives(s); }), family.end());
        if (family.size() == before) break;
    }
    printf("greatest closed family: %zu\n", family.size());
}
