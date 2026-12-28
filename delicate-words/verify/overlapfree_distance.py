"""Exact Hamming distance from trimmed Thue-Morse blocks to the nearest other overlap-free word (exhaustive).

T_r is the Thue-Morse block of length 2^r. For r = 3..RMAX and each trim (a, b) in {0,1}^2 all overlap-free binary words of the
length of T_r without its first a and last b letters are generated, letter by letter, and compared with it.
Usage: python3 -I overlapfree_distance.py [RMAX]   (default 6)
"""
import sys


def ends_in_overlap(w: str) -> bool:
    n = len(w)
    return any(w[n - p - 1:] == w[n - 2 * p - 1:n - p] for p in range(1, (n - 1) // 2 + 1))


def overlap_free(n: int) -> list[str]:
    level = [""]
    for _ in range(n):
        level = [w + c for w in level for c in "01" if not ends_in_overlap(w + c)]
    return level


def block(r: int) -> str:
    return "".join(str(bin(i).count("1") % 2) for i in range(2 ** r))


def dist(u: str, v: str) -> int:
    return sum(x != y for x, y in zip(u, v))


def main() -> None:
    rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for r in range(3, rmax + 1):
        t = block(r)
        words = {n: overlap_free(n) for n in (2 ** r, 2 ** r - 1, 2 ** r - 2)}
        for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
            s = t[a:len(t) - b]
            assert s in words[len(s)]
            d, w = min((dist(s, w), w) for w in words[len(s)] if w != s)
            if r >= 4 or a + b == 0:
                assert d == 2 ** (r - 2), (r, a, b, d)
            print(f"r={r} trim=({a},{b}) words={len(words[len(s)])} least distance={d}" + (f" nearest={w}" if r <= 4 else ""))
    print("OK")


if __name__ == "__main__":
    main()
