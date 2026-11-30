"""Outcome of Stanley's averaging game from {1..n}: normal play (last mover wins) and misere. Also the
Sprague-Grundy value. Usage: python3 game.py NMAX (imports extremes.py from this folder)"""
from __future__ import annotations

import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))  # works under python3 -I too
from extremes import moves  # noqa: E402

sys.setrecursionlimit(1_000_000)


@lru_cache(maxsize=None)
def grundy(s):
    opts = {grundy(t) for t in moves(s)}
    g = 0
    while g in opts:
        g += 1
    return g


@lru_cache(maxsize=None)
def misere_win(s):  # True if the player to move wins under misere play
    nxt = moves(s)
    if not nxt:
        return True  # no move: the previous player made the last move and loses
    return any(not misere_win(t) for t in nxt)


if __name__ == "__main__":
    for n in range(1, int(sys.argv[1]) + 1):
        s = tuple(range(1, n + 1))
        g = grundy(s)
        print(n, "normal:", "N" if g else "P", "grundy", g, "| misere:", "N" if misere_win(s) else "P", flush=True)
