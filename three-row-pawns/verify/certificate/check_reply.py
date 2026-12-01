"""Mechanical check of the checker's elimination of move parameters (Proposition 6, Lemma 7 of the paper).

For every position (K; b, c, d) with at most three A-columns and at most N pawns, compare
  * the checker's quantifier-free formula reply(K, b, c, d) ("some move leads into Q"), evaluated by Z3 at these
    integers, with
  * a literal enumeration of every legal move (every column move, every row-A move, and every row-B/row-C move with
    all choices of core columns, x singletons and y two-pawn columns), each target tested for membership in Q.
Also checks that reply == not member, i.e. the certificate's claim, on the same positions.
Usage: python3 check_reply.py N        (exits 1 on any disagreement)"""
import itertools, sys
from pathlib import Path
import z3 as Z
sys.path.insert(0, str(Path(__file__).resolve().parent))
import checker
C = checker.Candidate(Path(__file__).with_name("candidate.json"))
def inQ(K, b, c, d): return C.numeric(K, b, c, d)
def moves(K, b, c, d):
    ts = list(map(int, K)) if K else []
    def add(co, bb, cc, dd, s):
        if s & 1: co = co + [s]
        elif s == 2: bb += 1
        elif s == 4: cc += 1
        elif s == 6: dd += 1
        return co, bb, cc, dd
    # column moves on non-core columns
    if b: yield K, b - 1, c, d
    if c: yield K, b, c - 1, d
    if d:
        yield K, b + 1, c, d - 1; yield K, b, c + 1, d - 1; yield K, b, c, d - 1
    # column moves on core columns: any proper subset
    for i, t in enumerate(ts):
        rest = ts[:i] + ts[i + 1:]
        for s in range(t):
            if s & t == s:
                co, bb, cc, dd = add(rest, b, c, d, s)
                yield ''.join(map(str, sorted(co))), bb, cc, dd
    # row A: a nonempty set of core columns loses A
    for mask in range(1, 1 << len(ts)):
        co, bb, cc, dd = [], b, c, d
        for i, t in enumerate(ts):
            if mask >> i & 1: co, bb, cc, dd = add(co, bb, cc, dd, t & ~1)
            else: co = co + [t]
        yield ''.join(map(str, sorted(co))), bb, cc, dd
    # rows B (2) and C (4)
    for row, single in ((2, b), (4, c)):
        idx = [i for i, t in enumerate(ts) if t & row]
        for mask in range(1 << len(idx)):
            chosen = {idx[j] for j in range(len(idx)) if mask >> j & 1}
            co = ''.join(map(str, sorted(t & ~row if i in chosen else t for i, t in enumerate(ts))))
            for x in range(single + 1):
                for y in range(d + 1):
                    if not chosen and x == 0 and y == 0: continue
                    if row == 2: yield co, b - x, c + y, d - y
                    else: yield co, b + y, c - x, d - y
def main() -> None:
    N = int(sys.argv[1]); n = bad = 0
    for K in checker.CORES:
        pw = sum(bin(int(t)).count("1") for t in K)
        for b in range(N + 1):
            for c in range(N + 1 - b):
                for d in range((N - pw - b - c) // 2 + 1):
                    lit = any(inQ(*m) for m in moves(K, b, c, d))
                    enc = Z.is_true(Z.simplify(C.reply(K, b, c, d)))
                    n += 1
                    if lit != enc or enc == inQ(K, b, c, d):
                        bad += 1; print("DISAGREE", K or "-", b, c, d, "literal", lit, "formula", enc, "inQ", inQ(K, b, c, d))
    print(f"{n} positions with <= {N} pawns: formula = literal enumeration, and reply = not in Q: {'all' if not bad else bad} ")
    assert bad == 0, "the quantifier-free reply formula disagrees with the literal move enumeration"


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:  # a failed check: the only way this program reports a rejection
        print("REJECTED:", e, flush=True)
        sys.exit(3)
