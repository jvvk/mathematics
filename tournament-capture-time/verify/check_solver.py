"""Control for solve2: compares it with a plain game-tree computation on small random tournaments.
The plain version works on explicit positions (cop pair, robber vertex) and shares no code with the solver."""
import itertools, random, subprocess, sys
def plain(A, k):
    n = len(A); O = [[j for j in range(n) if j == i or A[i][j]] for i in range(n)]
    teams = list(itertools.combinations_with_replacement(range(n), k)); win = {}
    move = {C: {tuple(sorted(D)) for D in itertools.product(*(O[c] for c in C))} for C in teams}
    t = 0
    while True:                       # win[C, z] = rounds needed with cops on C to move and the robber on z
        t += 1; new = {}
        for C in teams:
            for z in range(n):
                if (C, z) in win or z in C: continue
                if any(z in D or all(y in D or (D, y) in win for y in O[z]) for D in move[C]): new[C, z] = t
        if not new: return None
        win.update(new)
        if any(all(z in C or (C, z) in win for z in range(n)) for C in teams): return t
def main():
    rng = random.Random(5); seen = {}
    for trial in range(120):
        n = rng.choice((7, 8, 9)); A = [[0] * n for _ in range(n)]
        if trial % 3 == 0:            # quadratic residues modulo 7: no vertex beats all others
            n = 7; A = [[int((j - i) % 7 in (1, 2, 4)) for j in range(7)] for i in range(7)]
            for _ in range(trial // 12):
                i, j = rng.sample(range(7), 2); A[i][j], A[j][i] = A[j][i], A[i][j]
        else:
            for i, j in itertools.combinations(range(n), 2):
                b = rng.random() < .5; A[i][j], A[j][i] = int(b), int(not b)
        out = subprocess.run(["./solve2"], input=f"{n}\n" + "\n".join("".join(map(str, r)) for r in A), text=True, capture_output=True, check=True).stdout.strip()
        one, two = plain(A, 1), plain(A, 2)
        want = "cop number 1" if one else f"n {n} two cops lose" if two is None else f"n {n} cop number 2 capture time {two}"
        if out != want: print("MISMATCH", A, out, want); return 1
        seen[want.split(" ", 2)[2]] = seen.get(want.split(" ", 2)[2], 0) + 1
    print("solver agrees with the plain computation on 120 small tournaments"); print(seen, file=sys.stderr); return 0
sys.exit(main())
