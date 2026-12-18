"""Independent check of the fixed-point side: unfold (Codex) each fixed point of the involution, then verify with my
own validator that the result is a closed walk of 2m non-colliding unit-step walkers on Z from (-m..m-1), that the map
is injective, and that the image count equals closed_A(2m, 2n) (computed by my own transfer count)."""
import sys
from direct_involution import involution, unfold
from check_codex_involution import my_histories
from walkers import closed_A

def valid_full(full, m):
    start = tuple(range(-m, m))
    if full[0] != start or full[-1] != start: return False
    for p, q in zip(full, full[1:]):
        if len(p) != 2*m or len(set(q)) != 2*m or list(q) != sorted(q): return False
        d = [b - a for a, b in zip(p, q)]
        if sorted(abs(x) for x in d) != [0]*(2*m - 1) + [1]: return False
    return True

for m, nmax in ((1, 5), (2, 5), (3, 4)):
    for n in range(1, nmax + 1):
        imgs = set(); ok = True; nfixed = 0
        for h in my_histories(m, 2*n):
            if involution(h, m) != h: continue
            nfixed += 1
            f = unfold(h, m)
            if not valid_full(f, m): ok = False
            assert f not in imgs, ('unfolding not injective', m, n)
            imgs.add(f)
        c = closed_A(2*m, 2*n)
        print(f"k={2*m} n={n} images={len(imgs)} closed2m={c} {'PASS' if ok and len(imgs) == c else 'FAIL'}", flush=True)
        assert ok and nfixed == len(imgs) == c, (m, n)
