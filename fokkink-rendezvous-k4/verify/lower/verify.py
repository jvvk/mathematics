"""Replay the strengthened K4 bound with Du's two global data files."""
import ctypes as ct
import hashlib
import io
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

import numpy as np

if not __debug__:
    raise SystemExit("Use Python without -O.")
HERE = Path(__file__).resolve().parent
S = 18 * 10**16
BASE = F(60480478, 18000000)
GAIN = F(426212385, 10**12)
SCALE = 10**8
SHA = "fe71481daf8f216255bd87c70acc8c106a33e1a9f9e3442a37206da1cd402de1"


def read_data(archive):
    with open(archive, "rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == SHA
    root = "anc/proof/anc/k4_global/"
    with ZipFile(archive) as f:
        def data(name):
            return np.load(io.BytesIO(f.read(root + name)), allow_pickle=False)
        a = data("certificates/global_certificate.npz")
        b = data("v17/final_Laplacian_certificate.npz")
    assert int(a["factor_scale"]) == 20000000
    assert int(b["prefix_denominator"]) == 10**10
    assert int(b["charge_denominator"]) == 10**6
    assert list(b["charge_numerators"]) == [60480478, 45500000, 35420000, 29259000]
    assert np.array_equal(b["global_indices"], np.arange(6298))
    leaves = ["".join(str(int(v)) for v in row if v >= 0) for row in a["leaves"]]
    beta = dict(zip(map(str, b["prefix_words"]), map(int, b["prefix_numerators"])))
    assert len(leaves) == len(set(leaves)) == 6298 and max(map(len, leaves)) == 12
    assert len(beta) == 2145 and min(beta.values()) >= 0
    assert not any(beta[u] for u in beta if len(u) <= 2)
    assert not set(leaves).intersection(beta)
    tree = set(leaves) | set(beta)
    assert all(w[:-1] in beta or len(w) == 1 for w in tree)
    for u in [""] + list(beta):
        assert {w[-1] for w in tree if w[:-1] == u} == set("0123"[:2+int(max("0"+u))])
    assert all(sum(beta[w[:i]] for i in range(1,len(w))) <= 10**10 for w in leaves)
    return leaves, beta, a["factor"]


def diag(w):
    """Same-history cost in millionths, before dividing by 18."""
    state, elapsed = 0, 0
    for v in w:
        elapsed += (18, 14, 11, 9)[state]
        state = max(state, int(v))
    return elapsed*10**6 + (60480478, 45500000, 35420000, 29259000)[state]


def ptr(a):
    assert a.flags.c_contiguous
    return ct.c_void_p(a.ctypes.data)


def costs(lib, words, beta):
    n = len(words)
    a = np.full((n,12), -1, np.int8)
    for i,w in enumerate(words):
        a[i,:len(w)] = list(map(int,w))
    raw = np.empty((n,n), np.int16)
    lib.costs(n,12,ptr(a),ptr(raw))
    assert 0 <= raw.min() and raw.max() < 400
    raw = raw.astype(np.int64)*10**6
    np.fill_diagonal(raw,[diag(w) for w in words])
    # For each i,j take the convex combination over their common prefixes.
    c = raw*10**10
    for u,b in beta.items():
        if b:
            ids = [i for i,w in enumerate(words) if w.startswith(u)]
            ix = np.ix_(ids,ids)
            c[ix] += b*(diag(u)-raw[ix])
    assert c.min() >= 2*S
    return c, raw


def decompose(lib, c, factor):
    # The bound on squared norms and Cauchy-Schwarz keep every partial
    # integer dot product strictly below 2^53, within the signed 64-bit range.
    assert factor.shape == c.shape and factor.dtype == np.int64
    assert np.abs(factor).max() < 35000000
    assert (factor**2).sum(axis=1).max() < 2**53
    z = np.ascontiguousarray(factor, dtype=np.int32)
    g = np.empty_like(c)
    lib.gram(len(g),ptr(z),ptr(g))
    assert np.array_equal(g,g.T)
    g *= S//(20000000**2)
    h = c - int(S*BASE) - g
    # Complete the Gram matrix with edge Laplacians.
    correction = np.maximum(-h,0)
    assert correction.max() < S//100
    assert np.count_nonzero(correction, axis=1).max() < 2000
    np.fill_diagonal(correction,0)
    g -= correction
    g.flat[::len(g)+1] += correction.sum(axis=1)
    residual = c - int(S*BASE) - g
    assert residual.min() >= 0
    assert np.abs(g).max() < 12*S and residual.max() < 12*S
    return g, residual


def small_mass(c,words,rows):
    # Restrict to the two regular opening patterns, retaining both
    # individual cross-cost minima for each exceptional word.
    u,v = [np.flatnonzero([w.startswith(s) for w in words]) for s in ("000","123")]
    assert np.all(c[np.ix_(u,v)] == 2*S)
    cross = [c[np.ix_(rows,idx)].min(axis=1) for idx in (u,v)]
    endpoint = F(18,1000)
    A, B = 3+BASE, F(43,18)+F(3251,2000)
    least = 10
    for i,j in set(zip(*cross)):
        a,b = F(int(i),S), F(int(j),S)
        # p is the absolute mass of 000. The mass of 123 is 1-r-p.
        # Minimize the quadratic in p over the entire real line.
        def floor(r):
            h = 1-r
            return (B*h*h + 2*r*h*b + 2*r*r
                    - ((2-B)*h + (a-b)*r)**2/(A+B-4))
        assert floor(0)+floor(1) <= 2*floor(F(1,2))  # concavity in r
        least = min(least, floor(0), floor(endpoint))
    print("Small-mass conditional lower bound", least, float(least), flush=True)
    assert least >= BASE+GAIN


def obstruction(words, raw):
    """Maximize over all common-prefix stopping choices on the fixed tree."""
    import csv
    with (HERE/"obstruction.csv").open() as f:
        masses = {words.index(w): int(v) for w,v in csv.reader(f)}
    assert min(masses.values()) > 0

    def best(u, ids):
        # Give every posterior a generous continuation charge of 3.41.
        state = elapsed = 0
        for letter in u:
            elapsed += (18,14,11,9)[state]
            state = max(state, int(letter))
        stop = (elapsed*10**6 + (18,14,11,9)[state]*3410000) * sum(masses[i] for i in ids)**2
        if words[ids[0]] == u:
            assert len(ids) == 1
            return stop
        groups = {}
        for i in ids:
            groups.setdefault(words[i][len(u)], []).append(i)
        split = sum(best(u+letter, group) for letter,group in groups.items())
        split += sum(masses[i]*masses[j]*int(raw[i,j]) for i in ids for j in ids
                     if words[i][len(u)] != words[j][len(u)])
        return max(stop,split) if u else split

    upper = F(best("",list(masses)), 18*10**6*sum(masses.values())**2)
    print("Fixed-tree ceiling in days",1+3*upper/4,float(1+3*upper/4),flush=True)
    assert upper < F('3.406')


def main(lib, archive):
    lib.costs.restype = lib.gram.restype = None
    lib.check.restype = ct.c_int64
    words,beta,factor = read_data(archive)
    c, raw = costs(lib,words,beta)
    obstruction(words,raw)
    del raw
    rows = np.array([i for i,w in enumerate(words) if w[:3] not in ("000","123")],np.int32)
    assert len(rows) == 860
    small_mass(c,words,rows)
    g, residual = decompose(lib,c,factor)
    print("Global decomposition checked.",flush=True)
    del c,factor
    angles = np.load(HERE/"tangents.npz",allow_pickle=False)
    for key,a,b,t in [("first",18,260,1000),("mid",260,550,1200),
                      ("center",550,715,500),("tail",715,1000,-325)]:
        z = angles[key]
        assert z.dtype == np.int32 and z.shape == (860,6298)
        assert np.abs(z.astype(np.int64)).sum(axis=1).max() < 3*SCALE
        margin = lib.check(len(words),len(rows),ptr(rows),ptr(g),ptr(residual),ptr(z),a,b,t)
        print(key,"gain at least",margin,"/ 10^12",flush=True)
        assert F(margin,10**12) >= GAIN
    result = 1+F(3,4)*(BASE+GAIN)
    print("Certified lower endpoint",result,float(result))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        file = str(Path(tmp)/"verify.so")
        subprocess.run(["c++","-O3","-ftrapv","-std=c++17","-shared","-fPIC",
                        str(HERE/"verify.cpp"),"-o",file],check=True)
        main(ct.CDLL(file),sys.argv[1])
