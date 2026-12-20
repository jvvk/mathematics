import ctypes as ct, sys, importlib.util
from pathlib import Path
import numpy as np
C = Path("/Users/vamshi/Documents/ChatGPT/robert fokkink/rendezvous/coupling")
spec = importlib.util.spec_from_file_location("gc", C/"global_check.py"); gc = importlib.util.module_from_spec(spec); spec.loader.exec_module(gc)
base=gc.base
lib=ct.CDLL("./joint.so"); lib.costs.restype=lib.gram.restype=None
words,beta,factor=base.read_data(sys.argv[1]); c,raw=base.costs(lib,words,beta)
n=len(words); exc=np.array([i for i,w in enumerate(words) if w[:3] not in ('000','123')],np.int32); rows=exc.repeat(4)
extra=gc.expand(lib,words,beta,rows,raw); del raw
g,res=base.decompose(lib,c,factor); del c,factor,g
S=float(base.S)
np.save("pair.npy",(res[np.ix_(rows,rows)]+extra[:,n:]).astype(np.float64)/S)
print("ok")
