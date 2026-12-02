"""Unit 1: compute K(t), b(t+1,t) (and b(q,t) for n <= BIV_MAX) for one n; save data/n{n}.json.
Resumable: skips n whose file exists. Usage: python run.py N [N2 ...]"""
from __future__ import annotations

import json
import os
import sys
import time

import flint

import hl

BIV_MAX = 12
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")


def run(n: int) -> None:
    path = os.path.join(DATA, f"n{n:02d}.json")
    if os.path.exists(path):
        print(f"n={n}: exists, skipped")
        return
    t0 = time.time()
    parts, K = hl.kostka_foulkes(n)
    t1 = time.time()
    Kinv = hl.unitri_inverse(K)
    B1 = hl.b_specialised(Kinv, K, flint.fmpz_poly([1, 1]))
    t2 = time.time()
    N = len(parts)
    rec = {
        "n": n,
        "partitions": [list(p) for p in parts],
        "K": [[[int(c) for c in K[i][j].coeffs()] for j in range(N)] for i in range(N)],
        "b_t1_t": [[[int(c) for c in B1[i][j].coeffs()] for j in range(N)] for i in range(N)],
    }
    if n <= BIV_MAX:
        Bq = hl.b_bivariate(Kinv, K)
        rec["b_qt"] = [[hl.mpoly_to_dict(Bq[i][j]) for j in range(N)] for i in range(N)]
    t3 = time.time()
    rec["timing_s"] = {"kostka_foulkes": round(t1 - t0, 3), "inverse_and_b1": round(t2 - t1, 3),
                       "bivariate": round(t3 - t2, 3), "total": round(t3 - t0, 3)}
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f)
    os.replace(tmp, path)
    print(f"n={n}: {N} partitions, total {t3 - t0:.2f}s {rec['timing_s']}")


if __name__ == "__main__":
    for a in sys.argv[1:]:
        run(int(a))
