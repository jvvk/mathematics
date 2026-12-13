"""divdiff from compparts.py (shared)."""
import sympy as sp
from low7 import z


def divdiff(H, pts):
    col = [sp.expand(H.subs(z, p)) for p in pts]
    out = [col[0]]
    for lev in range(1, len(pts)):
        col = [sp.expand(sp.cancel((col[i + 1] - col[i]) / (pts[i + lev] - pts[i]))) for i in range(len(col) - 1)]
        out.append(col[0])
    return out
