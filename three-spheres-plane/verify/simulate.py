"""Simulation of MSE 5097561 (independent of check_exact.py; numpy only).

Prints P(plane through the three random points meets segment AC) for the original problem, the same probability
conditional on a few fixed P_B, and a control: with the middle sphere of radius 0.7 the point P_B is no longer on the
sphere with diameter AC and the conditional probability moves away from 1/2, so the test can fail."""
import numpy as np

rng = np.random.default_rng(20261229)
A, C = np.array([-1.0, 0, 0]), np.array([1.0, 0, 0])


def sphere(n):
    v = rng.normal(size=(n, 3))
    return v / np.linalg.norm(v, axis=1)[:, None]


def meets(PA, PB, PC):
    n = np.cross(PA - PB, PC - PB)
    return ((A - PB) * n).sum(1) * ((C - PB) * n).sum(1) < 0


N = 2_000_000
p = meets(A + sphere(N), sphere(N), C + sphere(N)).mean()
print(f"original problem: {p:.4f} (n = {N}, SE {0.5 / N ** 0.5:.4f})")
for b in ([0.8, 0.6, 0.0], [0.0, 0.0, 1.0], [-0.5, 0.5, 0.5 ** 0.5]):
    b = np.array(b) / np.linalg.norm(b)
    q = meets(A + sphere(N), np.tile(b, (N, 1)), C + sphere(N)).mean()
    print(f"P_B fixed at {np.round(b, 3)}: {q:.4f}")
b = 0.7 * np.array([0.0, 0.0, 1.0])
q = meets(A + sphere(N), np.tile(b, (N, 1)), C + sphere(N)).mean()
print(f"control, P_B = {b} (off the sphere with diameter AC): {q:.4f}  (should differ from 0.5)")
