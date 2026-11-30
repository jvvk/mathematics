"""Independent exact audit; does not import the supplied programs."""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import sys


def successors(s):
    for a, b in combinations((i for i, c in enumerate(s) if c), 2):
        if (b - a) % 2 == 0:
            t = list(s)
            t[a] -= 1
            t[b] -= 1
            t[(a + b) // 2] += 2
            assert sum(i * i * (s[i] - t[i]) for i in range(len(s))) == (a - b) ** 2 // 2
            yield (a + 1, b + 1), tuple(t)


def exhaust(limit):
    print('n states edges terminals min max grundy', flush=True)
    for n in range(1, limit + 1):
        edges = 0
        terminals = set()

        @lru_cache(None)
        def visit(s):
            nonlocal edges
            children = list(successors(s))
            edges += len(children)
            if not children:
                terminals.add(s)
                return 0, 0, 0
            results = [visit(t) for _, t in children]
            gs = {r[2] for r in results}
            g = 0
            while g in gs:
                g += 1
            return 1 + min(r[0] for r in results), 1 + max(r[1] for r in results), g

        start = (1,) * n
        lo, hi, g = visit(start)
        assert lo == ((n - 1) // 2 if n % 2 else 2 * (n // 4))
        assert hi == (n**3 - (n if n % 2 else 4*n)) // 24
        print(n, visit.cache_info().currsize, edges, len(terminals), lo, hi, g, flush=True)
        if n == 13:
            print('n=13 winning first moves:', [p for p, t in successors(start) if visit(t)[2] == 0], flush=True)


def formulas(n):
    m = n // 2
    if n % 2:
        tau = Counter({m + 1: n})
        v = {x: (m-abs(x-m-1))*(m-abs(x-m-1)+1)//2 for x in range(1, n+1)}
    else:
        tau = Counter({m: m, m+1: m})
        v = {x: (m-min(abs(x-m), abs(x-m-1))-1)*(m-min(abs(x-m), abs(x-m-1)))//2
             for x in range(1, n+1)}
    return tau, v


def constructions(limit):
    total_firings = 0
    for n in range(1, limit + 1):
        tau, v = formulas(n)
        V = lambda x: v.get(x, 0)
        assert all(tau[x] + V(x-1) + V(x+1) - 2*V(x) == int(1 <= x <= n)
                   for x in range(-1, n+3)), n
        target_len = (n**3 - (n if n % 2 else 4*n)) // 24
        assert sum(v.values()) == target_len
        chips = tau.copy()
        odometer = Counter()
        firings = []
        active = deque(x for x in chips if chips[x] >= 2)
        queued = set(active)
        while active:
            x = active.popleft()
            queued.remove(x)
            assert chips[x] >= 2
            chips[x] -= 2
            chips[x-1] += 1
            chips[x+1] += 1
            odometer[x] += 1
            firings.append(x)
            for y in (x-1, x, x+1):
                if chips[y] >= 2 and y not in queued:
                    active.append(y)
                    queued.add(y)
        assert +chips == Counter(range(1, n+1))
        assert +odometer == +Counter(v)
        assert len(firings) == target_len
        total_firings += len(firings)
        chips = Counter(range(1, n+1))

        def average(a, b):
            assert a != b and (a-b) % 2 == 0 and chips[a] > 0 and chips[b] > 0
            chips[a] -= 1
            chips[b] -= 1
            chips[(a+b)//2] += 2

        for x in reversed(firings):
            average(x-1, x+1)
        assert +chips == tau
        chips = Counter(range(1, n+1))
        if n % 2:
            pairs = [(a, n+1-a) for a in range(1, n//2+1)]
        elif n % 4 == 2:
            pairs = [(a, n-a) for a in range(1, n//2)]
        else:
            k = n//4
            pairs = [p for i in range(k) for p in
                     [(2*k-2*i, 2*k+2+2*i), (2*k-1-2*i, 2*k+1+2*i)]]
        for a, b in pairs:
            average(a, b)
        assert len(pairs) == ((n-1)//2 if n % 2 else 2*(n//4))
        support = [x for x in chips if chips[x]]
        assert len(support) == len({x % 2 for x in support})
        assert sum(chips.values()) == n
        assert sum(x*c for x, c in chips.items()) == n*(n+1)//2
    print(f'Constructions n=1..{limit}: PASS; {total_firings} legal firings and reversed averaging moves', flush=True)


def fractional_counterexample():
    tau = {0: 2}
    v = {0: Fraction(1, 2)}
    stable = {x: tau.get(x, 0) + v.get(x-1, 0) + v.get(x+1, 0) - 2*v.get(x, 0)
              for x in (-1, 0, 1)}
    assert all(c <= 1 for c in stable.values())
    print('F2 real-valued counterexample: tau={0:2}, v={0:1/2}; tau+Delta(v)=', stable,
          '; true odometer u(0)=1 > v(0)=1/2', sep='', flush=True)


def symbolic():
    import sympy as s
    m, j, x, n = s.symbols('m j x n', integer=True, positive=True)
    T = lambda t: t*(t+1)/2
    odd = T(m) + 2*s.summation(T(j), (j, 0, m-1))
    even = 2*s.summation(T(j), (j, 0, m-1))
    variance = s.summation((x-(n+1)/2)**2, (x, 1, n))
    print('initial variance minus claimed expression:', s.simplify(variance-(n**3-n)/12))
    print('odd odometer sum minus claimed expression:', s.simplify(odd-((2*m+1)**3-(2*m+1))/24))
    print('even odometer sum minus claimed expression:', s.simplify(even-((2*m)**3-4*(2*m))/24))
    print('interior second difference:', s.expand(T(j-1)+T(j+1)-2*T(j)))
    print('odd pile second difference:', s.simplify(2*T(m-1)-2*T(m)))
    print('even pile second difference (m>=2):', s.simplify(T(m-2)-T(m-1)))
    # every identity above must hold, or the run fails (added at release: the printout alone did not fail)
    assert s.simplify(variance-(n**3-n)/12) == 0
    assert s.simplify(odd-((2*m+1)**3-(2*m+1))/24) == 0
    assert s.simplify(even-((2*m)**3-4*(2*m))/24) == 0
    assert s.expand(T(j-1)+T(j+1)-2*T(j)) == 1
    assert s.simplify(2*T(m-1)-2*T(m) + 2*m) == 0          # = 1 - n for n = 2m + 1
    assert s.simplify(T(m-2)-T(m-1) - (1 - m)) == 0        # = 1 - m at each pile site, n = 2m
    print('symbolic identities: PASS', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'exhaust':
        exhaust(int(sys.argv[2]))
    elif sys.argv[1] == 'construct':
        constructions(int(sys.argv[2]))
    elif sys.argv[1] == 'f2':
        fractional_counterexample()
    elif sys.argv[1] == 'symbolic':
        symbolic()
