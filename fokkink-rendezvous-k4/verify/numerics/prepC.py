import ctypes as ct, sys, importlib.util
from pathlib import Path
import numpy as np
C = Path("/Users/vamshi/Documents/ChatGPT/robert fokkink/rendezvous/coupling")
spec = importlib.util.spec_from_file_location("gc", C/"global_check.py"); gc = importlib.util.module_from_spec(spec); spec.loader.exec_module(gc)
base=gc.base
lib=ct.CDLL("./joint.so"); lib.costs.restype=lib.gram.restype=None
words,beta,factor=base.read_data(sys.argv[1]); c,raw=base.costs(lib,words,beta)
np.save("C.npy",c/(float(base.S)*1e10)); np.save("raw.npy",raw.astype(np.float64)/(18e6))
open("words.txt","w").write("\n".join(words))
import json; json.dump(beta,open("beta.json","w"))
print(c.min()/(float(base.S)*1e10))
