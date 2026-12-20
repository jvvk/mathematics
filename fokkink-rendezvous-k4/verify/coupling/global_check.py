"""Certify one private move per exceptional history, using the original tree."""
import ctypes as ct
from fractions import Fraction as F
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("original", HERE.parent/"lower"/"verify.py")
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
S = base.S
ptr = base.ptr
GAIN = F(1480, 10**6)


def expand(lib, words, beta, rows, raw):
    # Restrict the next visit for each exceptional leaf. Keep *all* four
    # actions even if some are equivalent under relabeling unseen locations.
    n = len(words)
    m = len(rows)
    extended = words + [words[i]+str(k%4) for k,i in enumerate(rows)]
    chars = np.full((n+m,12), -1, np.int8)
    for i,w in enumerate(extended):
        assert len(w) <= 12
        chars[i,:len(w)] = list(map(int,w))
    cost = np.empty((n+m,n+m),np.int16)
    lib.costs(n+m,12,ptr(chars),ptr(cost))
    # rho[i,j] is the probability of no stop at a common proper prefix.
    rho = np.full((m//4,n),10**10,np.int64)
    for u,weight in beta.items():
        if not weight:
            continue
        ii = [k for k,i in enumerate(rows[::4]) if words[i].startswith(u)]
        if ii:
            jj = [j for j,w in enumerate(words) if w.startswith(u)]
            rho[np.ix_(ii,jj)] -= weight
    assert rho.min() >= 0
    extra = np.empty((m,n+m),np.int64)
    cols = np.r_[np.arange(n),rows]
    for k,i in enumerate(rows):
        delta = 10**6 * cost[n+k].astype(np.int64) - raw[i,cols]
        # For equal original leaves we use the symmetric posterior
        # bound averaged over all continuations, even for unequal actions.
        delta[cols==i] = 0
        assert 0 <= delta.min() and delta.max() <= 400*10**6
        extra[k] = rho[k//4,cols]*delta
    assert np.array_equal(extra[:,n:],extra[:,n:].T)
    return extra


def main(lib,archive):
    lib.costs.restype = lib.gram.restype = None
    lib.coupled.restype = ct.c_int64
    words,beta,factor = base.read_data(archive)
    c,raw = base.costs(lib,words,beta)
    exceptional = np.array([i for i,w in enumerate(words) if w[:3] not in ('000','123')],np.int32)
    assert len(exceptional) == 860
    base.small_mass(c,words,exceptional)
    assert F(867850605965396981,258163825500000000) >= base.BASE+GAIN
    rows = exceptional.repeat(4)
    extra = expand(lib,words,beta,rows,raw)
    del raw
    g,residual = base.decompose(lib,c,factor)
    del c,factor
    print("Joint continuation costs and Gram decomposition checked.",flush=True)
    planes = np.load(HERE/"planes.npz",allow_pickle=False)
    for key,a,b,t in [("low",18,215,3000),("high",215,1000,0)]:
        z = planes[key]
        assert z.dtype == np.int32 and z.shape == (3440,6298)
        assert np.abs(z.astype(np.int64)).sum(axis=1).max() < 3*base.SCALE
        value = lib.coupled(len(words),len(rows),ptr(rows),ptr(g),ptr(residual),
                            ptr(extra),ptr(z),a,b,t)
        print(key,"conditional gain at least",value,"/ 10^12",flush=True)
        assert F(value,10**12) >= GAIN
    result = 1+F(3,4)*(base.BASE+GAIN)
    print("Unrestricted lower bound in days",result,float(result))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        file = str(Path(tmp)/"joint.so")
        subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",
                        str(HERE/"joint.cpp"),"-o",file],check=True)
        main(ct.CDLL(file),sys.argv[1])
