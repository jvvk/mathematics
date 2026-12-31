"""Check necklaces printed by construct.cpp: a permutation of 1..n with every cyclic neighbour sum a cube.

    (from verify/, where construct finds proof.txt)
    c++ -O3 -std=c++17 construct.cpp -o construct
    ./construct 122881 > neck_122881.txt
    python3 -I independent/claude_check_necklaces.py neck_122881.txt 122881 [more file/length pairs]

Each file is whitespace-separated labels; its length must equal the stated n, and n >= 473.
Shares no code with construct.cpp or verify.cpp. Exits 1 on any failure or on bad arguments."""

import sys


def is_cube(s: int) -> bool:
    t = round(s ** (1 / 3))
    return any((t + d) ** 3 == s for d in (-1, 0, 1))


def check(path: str, n: int) -> bool:
    a = list(map(int, open(path).read().split()))
    return (
        n >= 473
        and len(a) == n
        and sorted(a) == list(range(1, n + 1))
        and all(is_cube(a[i] + a[(i + 1) % n]) for i in range(n))
    )


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args or len(args) % 2:
        sys.exit("usage: claude_check_necklaces.py <file> <n> [<file> <n> ...]")
    ok = True
    for path, n in zip(args[::2], args[1::2]):
        good = check(path, int(n))
        ok &= good
        print(path, n, "OK" if good else "BAD")
    sys.exit(0 if ok else 1)
