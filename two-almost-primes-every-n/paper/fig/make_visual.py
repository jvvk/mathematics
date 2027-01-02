"""Draw visual.svg: for odd N <= 100,000, the number of primes p with N = p + 2m, m > 1 odd, squarefree,
Omega(m) <= 2 and p not dividing m (the shape of Theorem 5). Run from the folder root: python3 paper/fig/make_visual.py"""
import numpy as np

X = 100_001
M = X // 2 + 1
spf = np.zeros(M + X, dtype=np.int64)          # smallest prime factor up to X
for i in range(2, len(spf)):
    if spf[i] == 0:
        spf[i::i][spf[i::i] == 0] = i
prime = np.zeros(X + 1, bool); prime[2:] = spf[2:X + 1] == np.arange(2, X + 1)
omega = np.zeros(M, np.int64); sqf = np.ones(M, bool)
for m in range(2, M):
    q = spf[m]; r = m // q
    omega[m] = omega[r] + 1
    sqf[m] = sqf[r] and r % q != 0
good = np.zeros(M, bool)
good[3::2] = (omega[3::2] <= 2) & sqf[3::2]
count = {}
for N in range(3, X + 1, 2):
    c = 0
    for m in range(3, (N - 3) // 2 + 1, 2):
        p = N - 2 * m
        if good[m] and prime[p] and m % p != 0:
            c += 1
    count[N] = c
zero = [N for N, c in count.items() if c == 0]
W, H, x0, x1, y0, y1 = 760, 330, 70, 730, 260, 40
ymax = max(count.values()); top = 100 * -(-ymax // 100)
sx = lambda n: x0 + (x1 - x0) * n / 100_000
sy = lambda c: y0 - (y0 - y1) * c / top
out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Georgia, serif">',
       '<title>Number of ways to write odd N as p + 2m with m squarefree, Omega(m) at most 2, for odd N up to 100,000</title>',
       f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>',
       f'<g stroke="#999" stroke-width="1"><line x1="{x0}" y1="{y0}" x2="{x1}" y2="{y0}"/><line x1="{x0}" y1="{y1}" x2="{x0}" y2="{y0}"/></g>',
       '<g font-size="13" fill="#444" text-anchor="middle">']
for t in range(0, 100_001, 20_000):
    out.append(f'<text x="{sx(t):.1f}" y="278">{t:,}</text>')
out.append('</g><g font-size="13" fill="#444" text-anchor="end">')
for k in range(6):
    c = top * k // 5
    out.append(f'<text x="62" y="{sy(c) + 4:.1f}">{c:,}</text>')
out.append('</g>')
pts = sorted({(round(sx(N)), round(sy(c))) for N, c in count.items()})
out.append('<path d="' + "".join(f"M{a} {b}h0" for a, b in pts) + '" stroke="#2b5d8a" stroke-width="2" stroke-linecap="round" opacity="0.55"/>')
out.append(f'<text x="{(x0 + x1) / 2}" y="305" font-size="13" fill="#444" text-anchor="middle">odd N</text>')
out.append(f'<text x="20" y="{(y0 + y1) / 2}" font-size="13" fill="#444" text-anchor="middle" transform="rotate(-90 20 {(y0 + y1) / 2})">representations N = p + 2m</text>')
out.append('</svg>')
open("visual.svg", "w").write("\n".join(out) + "\n")
print("max", ymax, "zero count for N in", zero)
