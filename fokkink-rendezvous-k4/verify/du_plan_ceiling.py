"""Exact ceiling for Du's own certificate data (tree, prefix plan, charges).

For the leaf law in du_plan_witness.csv, compute x^T C_beta(s) x exactly, where
C_beta(s) is Du's matrix (45) with his prefix plan and charges (formal charge s).
Any bound of the form min_x x^T C x >= l, in particular any Gram certificate,
therefore has l at most this value.  Lemma 9.2 of Du needs l >= s, and x^T C(r) x = a + b r with 0 < b < 1, so no level
exceeds the fixed point a/(1-b).  Usage: python3 du_plan_ceiling.py DU_ZIP
"""
import csv, ctypes as ct, importlib.util, subprocess, sys, tempfile
from fractions import Fraction as F
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("lowerverify", HERE/"lower"/"verify.py")
base = importlib.util.module_from_spec(spec); spec.loader.exec_module(base)

def main(lib, archive):
    lib.costs.restype = None
    words, beta, _ = base.read_data(archive)
    pos = {w: i for i, w in enumerate(words)}
    with (HERE/"du_plan_witness.csv").open() as f:
        law = [(pos[w], int(k)) for w, k in csv.reader(f)]
    assert all(k > 0 for _, k in law) and len({i for i, _ in law}) == len(law)
    total = sum(k for _, k in law)

    def value(q1_raw):
        """x^T C(r) x with the state-1 raw charge 18 r (in millionths) = q1_raw."""
        charges = (q1_raw, 45500000, 35420000, 29259000)
        def diag(w):
            state, elapsed = 0, 0
            for v in w:
                elapsed += (18, 14, 11, 9)[state]
                state = max(state, int(v))
            return elapsed*10**6 + charges[state]
        base.diag = diag
        c, _ = base.costs(lib, words, beta)      # integer, units base.S
        num = sum(ki*kj*int(c[i, j]) for i, ki in law for j, kj in law)
        return F(num, total*total*base.S)

    s = base.BASE
    at_s, at_0 = value(60480478), value(0)
    assert 60480478 == s*18*10**6
    slope = (at_s - at_0)/s                      # x^T C(r) x = at_0 + slope r
    assert 0 < slope < 1
    for label, v in (("formal charge s (Du)", at_s), ("best formal charge", at_0/(1-slope))):
        days = 1 + F(3, 4)*v
        print(label, ": conditional", float(v), "days", float(days))
    fixed = 1 + F(3, 4)*at_0/(1-slope)
    print("exact fixed-point ceiling in days", fixed)
    assert 1 + F(3, 4)*at_s < F("3.52243") and fixed < F("3.5228")

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        so = str(Path(tmp)/"v.so")
        subprocess.run(["c++", "-O3", "-std=c++17", "-shared", "-fPIC", str(HERE/"lower"/"verify.cpp"), "-o", so], check=True)
        main(ct.CDLL(so), sys.argv[1])
