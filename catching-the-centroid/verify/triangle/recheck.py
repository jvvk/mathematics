"""Independent check of the enclosures in triangle.cpp, straight from the definitions; shares no code with it.

For random small boxes in (w0,w1,c0,c1) and random points in them: build the triangle, compute a(x) = Pr[x.Y <= 0] by clipping it with a half-plane and measuring the
area, integrate a along each edge by Gauss-Legendre quadrature between its breakpoints, and compare with the enclosures printed by `triangle enclose`.
The comparison allows 1e-11 for the ordinary rounding errors of this script. All 260 boxes must give finite enclosures, with both signs of c0 present.
Also checks P against Monte Carlo on a few triangles. Usage: python3 recheck.py path/to/triangle"""
import subprocess, sys
import numpy as np

NODES, WEIGHTS = np.polynomial.legendre.leggauss(30)

def require(ok: bool, what: object) -> None:
    if not ok:
        sys.exit(f"FAIL: {what}")

def triangle(w: np.ndarray, c: np.ndarray) -> np.ndarray:
    """Vertices with v_i.v_j = -c_k/(w_i w_j), placed in the plane by factoring the Gram matrix."""
    G = np.array([[(c.sum() - c[i]) / w[i] ** 2 if i == j else -c[3 - i - j] / (w[i] * w[j]) for j in range(3)] for i in range(3)])
    values, vectors = np.linalg.eigh(G)
    return vectors[:, 1:] * np.sqrt(values[1:])

def area(p: list[np.ndarray]) -> float:
    return 0.5 * abs(sum(p[i - 1][0] * p[i][1] - p[i - 1][1] * p[i][0] for i in range(len(p)))) if len(p) > 2 else 0.0

def share(v: np.ndarray, x: np.ndarray) -> float:
    """Pr[x.Y <= 0] for Y uniform in the triangle v (Sutherland-Hodgman clipping)."""
    out = []
    for i in range(3):
        p, q = v[i - 1], v[i]
        a, b = p @ x, q @ x
        if a <= 0: out.append(p)
        if (a < 0 < b) or (b < 0 < a): out.append(p + a / (a - b) * (q - p))
    return area(out) / area(list(v))

def moments(v: np.ndarray, k: int) -> tuple[float, float]:
    p, q = v[(k + 1) % 3], v[(k + 2) % 3]
    cuts = sorted({0.0, 1.0} | {t for u in v for a, b in [(p @ u, q @ u)] if a * b < 0 for t in [a / (a - b)]})
    e = m = 0.0
    for lo, hi in zip(cuts, cuts[1:]):
        t = lo + (hi - lo) * (NODES + 1) / 2
        f = np.array([share(v, p + s * (q - p)) for s in t])
        e += (hi - lo) / 2 * (WEIGHTS @ f)
        m += (hi - lo) / 2 * (WEIGHTS @ (f * t))
    return e, m

def main() -> None:
    rng = np.random.default_rng(2026)
    boxes = []
    while len(boxes) < 260:
        c0 = rng.uniform(-.3, 1 / 3)
        c1 = rng.uniform(max(c0, 0), (1 - c0) / 2)
        c, w = np.array([c0, c1, 1 - c0 - c1]), rng.uniform(.185, .405, 2)
        h = 10 ** rng.uniform(-5, -2.5)
        if c[0] * c[1] + c[1] * c[2] + c[2] * c[0] < .02 or not .19 < 1 - w.sum() < .4 or abs(c0) < 2 * h: continue
        boxes.append([*w, c0, c1, h])
    text = "".join(" ".join(repr(float(x)) for x in b) + "\n" for b in boxes)
    lines = subprocess.run([sys.argv[1], "enclose"], input=text, capture_output=True, text=True, check=True).stdout.splitlines()
    require(len(lines) == len(boxes), "one line per box")
    used = obtuse = checks = 0
    slack = 1e-11
    for b, line in zip(boxes, lines):
        require(line != "undefined", ("no enclosure", b))
        x = np.array(line.split(), float)
        require(len(x) == 17 and np.isfinite(x).all() and (x[0:14:2] <= x[1:14:2]).all(), ("malformed enclosure", b, line))
        require((x[1:14:2] - x[0:14:2]).max() < 1, ("useless enclosure", b))
        used += 1; obtuse += b[2] < 0
        for _ in range(2):
            q = np.array(b[:4]) + b[4] * rng.choice([-1, 1, rng.uniform(-1, 1)], 4)
            w, c = np.array([q[0], q[1], 1 - q[0] - q[1]]), np.array([q[2], q[3], 1 - q[2] - q[3]])
            v = triangle(w, c)
            require(np.allclose(w @ v, 0, atol=1e-9), ("triangle", b))
            em = [moments(v, k) for k in range(3)]
            true = [e for e, _ in em] + [m for _, m in em]
            true.append(float(w @ true[:3]))
            for i, y in enumerate(true):
                require(x[2 * i] - slack <= y <= x[2 * i + 1] + slack, (b, i, y, x[2 * i:2 * i + 2])); checks += 1
            for i in range(3):
                require(share(v, v[i]) <= x[14 + i] + slack, (b, i)); checks += 1
    require(used == 260 and checks == 5200 and 50 <= obtuse <= 210, (used, checks, obtuse))
    print(f"{used} boxes ({obtuse} with c0 < 0), {checks} comparisons, all inside the enclosures")
    for w, c in ((np.ones(3) / 3, np.ones(3) / 3), (np.array([.25, .35, .4]), np.array([-.1, .5, .6])), (np.array([.4, .3, .3]), np.array([.1, .2, .7]))):
        v = triangle(w, c)
        P = sum(w[k] * moments(v, k)[0] for k in range(3))
        r = np.sort(rng.random((2, 4_000_000, 2)), axis=2)
        X = [np.stack([s[:, 0], s[:, 1] - s[:, 0], 1 - s[:, 1]], 1) @ v for s in r]
        mc = np.mean(np.einsum("ij,ij->i", *X) <= 0)
        require(abs(mc - P) < 5 * .5 / 2000, (mc, P))
        print(f"P = {P:.9f}, Monte Carlo {mc:.5f}")
    require(abs(sum(moments(triangle(np.ones(3) / 3, np.ones(3) / 3), k)[0] for k in range(3)) / 3 - 1 / 3 - np.log(3) / 6) < 1e-12, "value at the centre")

if __name__ == "__main__":
    main()
