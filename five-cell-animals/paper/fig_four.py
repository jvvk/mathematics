"""TikZ for the {0,1,2,4,5} tiling of Theorem 2(a) (heights mod 4): fig_four.tex. Asserts exact cover before drawing."""
A = [0, 1, 2, 4, 5]; S, h = 3, 3
D = {0: (1, 0), 1: (0, 1), 2: (-1, 0), 3: (0, -1)}
def placed(c):
    row, z = (c[0]+c[1]) % 5, (c[0]-c[1]) % 4; out = []
    X, Xp = (lambda y: y % 4 == 0), (lambda y: y % 4 == 2)          # digits 0 and 1 of the height: t=0, j=1
    if row == 0: out += [0]*X(z)+[1]*X(z-S)
    if row == h: out += [3]*Xp(z)+[2]*Xp(z-S)
    return out
N = 12; cover = {}
for x in range(-8, N+8):
    for y in range(-8, N+8):
        for o in placed((x, y)):
            for a in A: cover.setdefault((x+a*D[o][0], y+a*D[o][1]), []).append((o, (x, y)))
assert all(len(cover[x, y]) == 1 for x in range(N) for y in range(N))
fill = {0: "black!8", 1: "black!30", 2: "black!50", 3: "black!75"}
L = [r"\begin{tikzpicture}[scale=0.42]"]
inside = {}
for x in range(N):
    for y in range(N): o, c = cover[x, y][0]; L.append(rf"\fill[{fill[o]}] ({x},{y}) rectangle +(1,1);"); inside.setdefault((o, c), []).append((x, y))
L.append(rf"\draw[black!55,very thin] (0,0) grid ({N},{N});")
for o in range(4):
    full = sorted(k for k, v in inside.items() if k[0] == o and len(v) == 5); k = min(full, key=lambda k: abs(k[1][0]-6)+abs(k[1][1]-6))
    col = "black" if o < 2 else "white"
    for x, y in inside[k]: L.append(rf"\node[{col},font=\scriptsize\bfseries] at ({x+.5},{y+.5}) {{{'ABCD'[o]}}};")
L.append(r"\end{tikzpicture}")
open("fig_four.tex", "w").write("\n".join(L)+"\n"); print("ok")
