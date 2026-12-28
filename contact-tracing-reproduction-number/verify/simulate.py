"""Direct simulation of the limit process (no formulas). Two estimates:
 comp: infections per individual pooled over many whole components  (what R_ind is meant to be)
 grow: mean total offspring of individuals born at births N0+1..N1 of a growing process (R_prop)."""
import random, re, sys, math
from pathlib import Path
from multiprocessing import Pool
from explore import R_corr, R_print, growth

def component(be, b, ga, de, rng):
    k, n, z = 1, 1, 0
    tot = be+ga+de
    while k:
        x = rng.random()*tot
        if x < b: k += 1; n += 1
        elif x < be: z += 1
        elif x < be+ga: k -= 1
        else: break
    return n, n-1+z

def comp_job(a):
    be, ga, de, p, reps, seed = a; rng = random.Random(seed); out = []
    N = Z = 0; sq = []
    for _ in range(reps):
        n, z = component(be, be*p, ga, de, rng); N += n; Z += z; sq.append((n, z))
    R = Z/N; se = math.sqrt(sum((z-R*n)**2 for n, z in sq))/N
    return R, se

def grow_once(be, ga, de, p, N0, N1, rng):
    while True:
        comp = {0: [0]}; alive = [0]; where = {0: 0}; cid = [0]; off = [0]; nc = 1
        def kill(i):
            j = where.pop(i); l = alive.pop()
            if l != i: alive[j] = l; where[l] = j
        while alive:
            if len(off) >= N1:   # follow only components that hold a cohort member
                alive_ids = [i for i in alive if N0 <= i < N1]
                if not alive_ids: break
                keep = {cid[i] for i in alive_ids}
                if len(alive) > sum(len(comp[c]) for c in keep):
                    for i in list(alive):
                        if cid[i] not in keep: comp[cid[i]].remove(i); kill(i)
            i = alive[rng.randrange(len(alive))]; x = rng.random()*(be+ga+de)
            if x < be:
                off[i] += 1; j = len(off); off.append(0)
                if x < be*p: c = cid[i]
                else: c = nc; nc += 1; comp[c] = []
                if j >= N1 and c not in {cid[i]}: cid.append(c); comp.pop(c); continue
                cid.append(c); comp[c].append(j); where[j] = len(alive); alive.append(j)
            elif x < be+ga: comp[cid[i]].remove(i); kill(i)
            else:
                for m in comp[cid[i]]: kill(m)
                comp[cid[i]] = []
        if len(off) >= N1: return sum(off[N0:N1])/(N1-N0)

def grow_job(a):
    be, ga, de, p, reps, seed = a; rng = random.Random(seed)
    return [grow_once(be, ga, de, p, 1500, 3000, rng) for _ in range(reps)]

def judge(sim, se, want):
    global BAD
    ok = all(map(math.isfinite, (sim, se, want))) and se > 0 and abs(sim-want) <= 4.5*se
    BAD += not ok   # NaN, infinity or a zero error count as failures
BAD = 0

def quoted(ind, gr):
    """The simulated values and errors quoted in the paper must be the ones obtained here."""
    global BAD
    tex = re.sub(r"\s+", " ", (Path(__file__).resolve().parent.parent/"paper"/"tracing.tex").read_text())
    n = r"(\d\.\d{3})"
    got = re.findall(rf"simulation gave \${n}\\pm{n}\$ for \$\\Rind\$ and \${n}\\pm{n}\$ for \$\\Rgr\$", tex)
    want = [tuple(f"{x:.3f}" for x in (*ind, *gr))]
    print('quoted in the paper', got, 'obtained', want); BAD += got != want

if __name__ == '__main__':
    with Pool(6) as P:
        print('component-pooled ratio against the two formulas')
        cases = [(1, 1, 1, .3), (3, .05, 1, .3), (.75, .25, .25, .7)]
        for c, (R, se) in zip(cases, P.map(comp_job, [(*c, 300000, 7+i) for i, c in enumerate(cases)])):
            print(f'  {c}: sim={R:.4f}+-{se:.4f} corrected={R_corr(*c):.4f} printed={R_print(*c):.4f}'); judge(R, se, R_corr(*c))
            if c == (3, .05, 1, .3): ind = R, se
        print('growth-phase cohort mean against R_prop', flush=True)
        for c in [(3, 1, .1, .5), (3, .05, 1, .3), (.75, .25, .05, .3)]:
            r = sum(P.map(grow_job, [(*c, 8, 100+i) for i in range(6)]), [])
            m = sum(r)/len(r); se = math.sqrt(sum((x-m)**2 for x in r)/len(r)/(len(r)-1))
            print(f'  {c}: sim={m:.4f}+-{se:.4f} Rprop={growth(*c)[1]:.4f} R_ind={R_corr(*c):.4f}', flush=True); judge(m, se, growth(*c)[1])
            if c == (3, .05, 1, .3): gr = m, se
    quoted(ind, gr)
    print('disagreements', BAD); sys.exit(1 if BAD else 0)
