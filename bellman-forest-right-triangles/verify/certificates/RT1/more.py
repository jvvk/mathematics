"""Reproduce the independent multi-segment runs quoted in README.md."""
from explore import run
for m in [False,True]:
    for t in [35,32,37,40,30,28]:
        for n in [4,5]:
            run(t,m,n)
