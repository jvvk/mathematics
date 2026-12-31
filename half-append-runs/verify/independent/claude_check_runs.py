"""Independent check (Claude) of Codex r1 for MO 177996. Shares no code with check.py / orbit.cpp.

(a) Build the word directly (append last half, longer half when odd) to length > 4e7 and compare g(L_n - 1), the run
    of ones starting at L_n - 1, with r_n from the greedy recursion r_n = 1 + r_{p(D_n - 1)}, r_{-1} = 0.
(b) Exact orbit x_i = a_i/2^i with a_0 = 1, a_i = 3a_{i-1} mod 2^i (that is, x -> frac(3x/2) from x_0 = 1): min over
    1 <= i <= 2^14 of min(x_i, 1 - x_i), compared with the first line of orbit_r1.out (Codex r1 orbit checker,
    shipped beside this file): closest step 2924, floor(gap * 2^64) = 2211421577136354. Exits 1 on any mismatch.
"""
import sys
if not __debug__:
    sys.exit("run without -O: the checks use assert")

def word(limit: int) -> tuple[bytearray, list[int]]:
    w = bytearray([0, 0, 1]); Ls = [3]
    while len(w) < limit:
        L = len(w); w += w[L // 2:]; Ls.append(len(w))
    return w, Ls

def main() -> int:
    w, Ls = word(4 * 10**7)
    nmax = len(Ls) - 2
    L = [3]; D = []
    for n in range(nmax + 1):
        D.append((L[n] + 1) // 2); L.append(L[n] + D[n])
    weights = [1] + D            # index 0 <-> weight index -1
    def p(x: int) -> int:        # last greedy index, in shifted indexing (0 <-> -1)
        last = None
        for idx in range(len(weights) - 1, -1, -1):
            if weights[idx] <= x:
                x -= weights[idx]; last = idx
                if x == 0: break
        assert x == 0
        return last
    r = [0]                      # r[0] <-> r_{-1}
    bad = 0; skipped = []
    for n in range(nmax + 1):
        r.append(1 + r[p(D[n] - 1)])
        s = L[n] - 1; g = 0
        while s + g < len(w) and w[s + g] == 1: g += 1
        if s + g >= len(w):              # the run reaches the end of the built word: not decidable here
            skipped.append(n); continue
        bad += (g != r[n + 1]) or (L[n] != Ls[n])
    bad += any(n < nmax - 1 for n in skipped)   # only the last joins may run off the end
    print(f"(a) steps checked {nmax + 1 - len(skipped)} of {nmax + 1} (word length {len(w)}; undecidable at the end: "
          f"{skipped}), mismatches {bad}, run lengths {sorted(set(r[1:]))}")
    best = None; a = 1
    for i in range(1, 2**14 + 1):
        a = (3 * a) % (1 << i)
        gap = min(a, (1 << i) - a)              # gap * 2^i
        val = (gap << 64) >> i                  # floor(gap_real * 2^64)
        if best is None or val < best[0]: best = (val, i)
    print(f"(b) min floor(gap*2^64) = {best[0]} at step {best[1]}; orbit_r1.out: 2211421577136354 at 2924 -> "
          f"{'MATCH' if best == (2211421577136354, 2924) else 'DIFFER'}")
    return 1 if bad or best != (2211421577136354, 2924) else 0

if __name__ == "__main__":
    sys.exit(main())
