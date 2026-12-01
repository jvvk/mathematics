"""Cross-check cores.cpp against three.py, an independent solver of the full 3-row game (positions as multisets of
columns up to row permutations, Grundy values by memoised search), on every position with at most three A-columns,
b, c <= 6, d <= 4 and at most T pawns. Also prints the Grundy values of the 3 x n boards for n <= 9 and checks that
for odd n = 5, 7, 9 the only winning first move (up to symmetry) is to F3 + D(n-3).
Usage: python3 crosscheck.py T P.txt"""
import itertools, sys
from three import grundy, canon, successors
def main() -> None:
    T, Pfile = int(sys.argv[1]), sys.argv[2]
    S = set()
    for line in open(Pfile):
        p = line.split(); S.add(((p[0] if len(p) == 4 else ""),) + tuple(map(int, p[-3:])))
    cores = [''.join(x) for n in range(4) for x in itertools.combinations_with_replacement('1357', n)]
    n = bad = 0
    for K in cores:
        pw = sum(bin(int(t)).count('1') for t in K)
        for b, c, d in itertools.product(range(7), range(7), range(5)):
            if pw + b + c + 2 * d > T: continue
            x = [0] * 8
            for t in K: x[int(t)] += 1
            x[2] += b; x[4] += c; x[6] += d
            n += 1
            if (grundy(canon(tuple(x))) == 0) != ((K, b, c, d) in S): bad += 1; print("MISMATCH", K or "-", b, c, d)
    print(f"cores.cpp vs three.py: {n} positions, {bad} mismatches")
    assert bad == 0
    G = [grundy(canon(tuple([0] * 7 + [m]))) for m in range(1, 10)]
    print("Grundy(3 x n), n = 1..9:", G)
    assert G == [3, 1, 0, 4, 2, 5, 6, 7, 4]
    for m in (5, 7, 9):
        start = canon(tuple([0] * 7 + [m]))
        wins = [s for s in successors(start) if grundy(s) == 0]
        target = canon(tuple([0] * 6 + [m - 3, 3]))
        assert wins == [target], (m, wins)
    print("odd n = 5, 7, 9: the unique winning first move leads to F3 + D(n-3)")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:  # a failed check: the only way this program reports a rejection
        print("REJECTED:", e, flush=True)
        sys.exit(3)
