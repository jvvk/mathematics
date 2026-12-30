"""p_4 by a second route (Claude): twice the area is 4 cos x cos u cos v on the cube (gaps a+b, a-b, pi-a+c, pi-a-c,
x = a - pi/2, b = u+v, c = u-v, Jacobian 4), so p_4 = 3 Vol / pi^3 with
Vol = 8 * int_{cos x cos u >= pi/4, x,u >= 0} arccos(pi / (4 cos x cos u)) du dx. Tanh-sinh quadrature (mpmath)."""
import mpmath as mp
mp.mp.dps = 30
c = mp.pi / 4
X = mp.acos(c)
inner = lambda x: mp.quad(lambda u: mp.acos(c / (mp.cos(x) * mp.cos(u))), [0, mp.acos(c / mp.cos(x))])
vol = 8 * mp.quad(inner, [0, X])
p4 = 3 * vol / mp.pi ** 3
# Acceptance: real to quadrature precision, and within 1e-28 of the paper's 48-place value (28 digits).
assert abs(mp.im(p4)) < mp.mpf("1e-40"), p4
p4 = mp.re(p4)
paper = mp.mpf("0.126493723960229563174324314039927184784534718569")
gap = abs(p4 - paper)
line = f"p4 = {mp.nstr(p4, 25)}; |p4 - paper value| = {mp.nstr(gap, 3)}"
print(line)
from pathlib import Path
import os
if not os.environ.get("MUTATION_RUN"):  # mutation runs never overwrite the archived output
    (Path(__file__).resolve().parent / "p4_cube.txt").write_text(line + "\n")
assert gap < mp.mpf("1e-28"), "disagrees with the paper beyond 28 digits"
