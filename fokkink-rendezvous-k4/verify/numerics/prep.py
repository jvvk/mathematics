# Build float data: G/S, and for each extended row i the reduced column costs pieces.
import ctypes as ct, sys, subprocess, importlib.util
from pathlib import Path
import numpy as np
C = Path("/Users/vamshi/Documents/ChatGPT/robert fokkink/rendezvous/coupling")
spec = importlib.util.spec_from_file_location("gc", C/"global_check.py"); gc = importlib.util.module_from_spec(spec); spec.loader.exec_module(gc)
base=gc.base
lib=ct.CDLL("./joint.so"); lib.costs.restype=lib.gram.restype=None; lib.coupled.restype=ct.c_int64
words,beta,factor=base.read_data(sys.argv[1]); c,raw=base.costs(lib,words,beta)
n=len(words)
exc=np.array([i for i,w in enumerate(words) if w[:3] not in ('000','123')],np.int32); rows=exc.repeat(4); m=len(rows)
extra=gc.expand(lib,words,beta,rows,raw); del raw
g,res=base.decompose(lib,c,factor); del c,factor
S=float(base.S)
np.save("G.npy",g/S)
isE=np.zeros(n,bool); isE[exc]=True
# regular part: 2*(res+extra) ; exceptional part: min_k (res+extra_ext)
R=res[rows].astype(np.float64)/S          # m x n
X=extra[:,:n].astype(np.float64)/S
reg=2*(R+X); reg[:,isE]=np.inf
ext=extra[:,n:].astype(np.float64)/S      # m x m, columns grouped by 4 per exceptional leaf
ext=ext.reshape(m,len(exc),4).min(axis=2) # m x 860
E=np.full((m,n),np.inf); E[:,exc]=R[:,exc]+ext
np.save("reg.npy",reg); np.save("ext.npy",E); np.save("rows.npy",rows); np.save("isE.npy",isE)
print("ok",np.isfinite(reg).sum(1).min(),flush=True)
