import copy, random
def freeze(n): return (n[0], tuple((freeze(c), m) for c, m in n[1]))
def depth(n): return 1 + max((depth(c) for c, m in n[1]), default=0)
def nodes(n, acc):
    acc.append(n)
    for c, m in n[1]: nodes(c, acc)
    return acc
def deg(n):  # matching number upper bound = number of non-leaf vertices
    return 1 + sum(m * deg(c) for c, m in n[1])
def nedges(n): return n[0] + sum(m * (1 + nedges(c)) for c, m in n[1])

def rand_star(rng): return [rng.randint(1, 24), []]

def mutate(F, rng):
    F = copy.deepcopy(F)
    mv = rng.random()
    if mv < 0.08 and len(F) < 3:
        F.append([rand_star(rng), rng.randint(1, 4)]); return F
    if mv < 0.12 and len(F) > 1:
        F.pop(rng.randrange(len(F))); return F
    if mv < 0.20:
        e = rng.choice(F); e[1] = max(1, e[1] + rng.choice([-1, 1])); return F
    t = rng.choice(F)[0]
    n = rng.choice(nodes(t, []))
    mv = rng.random()
    if mv < 0.30:
        n[0] = max(0, n[0] + rng.choice([-2, -1, 1, 2]))
    elif mv < 0.60 and n[1]:
        e = rng.choice(n[1])
        e[1] = max(1, rng.choice([e[1] - 1, e[1] + 1, e[1] * 2, e[1] // 2, e[1] + rng.randint(-8, 8)]))
    elif mv < 0.75:
        n[1].append([rand_star(rng), rng.choice([1, 1, 2, 3, 5, 10, 30])])
    elif mv < 0.87 and n[1]:
        n[1].pop(rng.randrange(len(n[1])))
    elif mv < 0.94 and n[1]:
        e = rng.choice(n[1]); e[0] = [rng.randint(0, 3), [[e[0], rng.choice([1, 2, 5, 20])]]]
    else:
        n[0], n[1] = rng.randint(0, 3), [[[n[0], n[1]], rng.choice([1, 2, 5, 20])]]
    return F

