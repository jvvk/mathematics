"""Theorem 1.2, range I (Proposition 5.1 of the paper).
Run with Python 3 and python-flint 0.9.0. Full verification takes several minutes.
--quick trusts the supplied degree lists, checking only the interval logic and small N.
"""
import argparse
from math import isqrt
from functools import lru_cache
from flint import nmod_poly

GROUPS = [
    {
        71: [2, 12],
        89: [3, 4, 10],
        97: [1, 1, 17],
        107: [3, 5, 13],
        109: [4, 6, 11],
    },
    {
        89: [3, 4, 10],
        107: [3, 5, 13],
        109: [4, 6, 11],
        137: [1, 1, 25],
    },
    {
        139: [5, 5, 17],
        167: [33],
        173: [15, 19],
    },
    {
        223: [3, 4, 8, 29],
        227: [5, 8, 32],
        233: [1, 3, 17, 25],
        257: [1, 2, 5, 21, 22],
        269: [2, 2, 49],
        277: [1, 1, 22, 31],
    },
    {
        359: [1, 3, 17, 50],
        373: [22, 22, 30],
        383: [3, 4, 31, 38],
        397: [1, 6, 12, 60],
    },
    {
        673: [26, 45, 63],
        691: [4, 8, 29, 97],
        709: [1, 1, 48, 91],
        719: [11, 13, 58, 61],
    },
    {
        1291: [1, 8, 21, 65, 70, 93],
        1297: [1, 1, 1, 3, 23, 230],
        1301: [2, 8, 12, 238],
        1307: [2, 6, 12, 17, 224],
        1321: [44, 89, 131],
    },
    {
        2503: [2, 3, 8, 9, 21, 457],
        2521: [5, 25, 474],
        2539: [4, 4, 8, 24, 66, 401],
        2551: [1, 2, 4, 49, 88, 366],
        2557: [9, 25, 25, 50, 118, 131, 153],
        2579: [2, 3, 4, 7, 18, 481],
    },
    {
        4931: [2, 13, 20, 45, 274, 632],
        4933: [1, 15, 110, 860],
        4943: [10, 28, 123, 215, 612],
        4957: [1, 1, 2, 19, 25, 25, 53, 865],
        4973: [1, 1, 5, 34, 37, 55, 119, 126, 616],
        4987: [2, 2, 8, 27, 79, 111, 768],
        4993: [5, 7, 18, 36, 414, 518],
    },
    {
        9743: [22, 27, 32, 40, 60, 69, 468, 1230],
        9833: [10, 780, 1176],
        9851: [5, 61, 1904],
    },
    {
        18913: [4, 15, 95, 856, 2812],
        18947: [507, 3282],
        19181: [23, 38, 142, 156, 538, 866, 2073],
    },
    {
        37549: [5, 10, 14, 14, 18, 19, 21, 2008, 5400],
        37643: [7, 24, 51, 83, 229, 246, 6888],
        37657: [180, 185, 230, 247, 544, 604, 663, 778, 4100],
        37693: [8, 22, 27, 33, 374, 1301, 1676, 1686, 2411],
        37717: [4, 8, 11, 41, 44, 164, 171, 7100],
        37799: [35, 103, 173, 340, 488, 2742, 3678],
    },
    {
        70457: [16, 244, 473, 702, 1367, 2322, 8967],
        70549: [4, 47, 50, 52, 56, 325, 2161, 11414],
        70607: [29, 83, 114, 116, 287, 343, 656, 812, 3269, 8412],
        70619: [81, 595, 725, 1122, 11600],
        70621: [5, 7, 19, 20, 20, 29, 123, 373, 398, 2893, 3710, 6527],
    },
    {
        140237: [5, 16, 107, 146, 177, 4318, 10174, 13104],
        140297: [4, 27, 355, 659, 2606, 3493, 7738, 13177],
        140339: [8, 12, 75, 82, 2353, 2809, 3656, 19072],
        140443: [21, 27, 85, 355, 3322, 3932, 4111, 16235],
        140533: [4, 28, 107, 120, 121, 430, 1052, 10015, 16229],
        140627: [4, 9, 29, 38, 106, 1052, 1245, 1915, 23727],
    },
]


def prime(p):
    return p >= 2 and all(p % i != 0 for i in range(2, isqrt(p)+1))


@lru_cache(None)
def factor_degrees(p, m):
    if 5*m >= p or not prime(p):
        raise ValueError((p,m))
    coeff = [1]
    for k in range(1,m+1):
        u = coeff[-1] * pow(k, -5, p)
        for j in range(5):
            u = u * (5*k-j) % p
        coeff.append(u)
    f = nmod_poly(coeff,p)
    unit, factors = f.factor()
    product = nmod_poly([unit],p)
    degrees = []
    for g, count in factors:
        product *= g**count
        degrees.extend([g.degree()]*count)
    if product != f or f.degree() != m:
        raise ArithmeticError((p,m))
    return sorted(degrees)


def positive_sums(degrees):
    sums = {0}
    for d in degrees:
        sums |= {s+d for s in sums}
    return sums - {0}


def check_group(group, quick):
    sets = []
    for p,L in group.items():
        if not prime(p) or p <= 5 or sum(L) != p//5 or min(L) < 1:
            raise ArithmeticError(p)
        if not quick and factor_degrees(p,p//5) != L:
            raise ArithmeticError(f'Incorrect factor list at {p}')
        sets.append(positive_sums(L))
    # One of the two integers must belong to the first set. The second
    # then has to hit all the sets the first integer missed.
    for first in sets[0]:
        others = [S for S in sets if first not in S]
        if not others or set.intersection(*others):
            raise ArithmeticError(f'Two integers may suffice in group {list(group)}')
    return max(group)//5+1, (2*min(group)-1)//5


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    args = parser.parse_args()
    if args.quick:
        print('Quick mode: assuming the supplied group factorizations.')
    for n in range(2,22):
        possible = set(range(1,n//2+1))
        for p in range(5*n+1,5*n+1000):
            if prime(p):
                possible &= positive_sums(factor_degrees(p,n))
                if not possible:
                    break
        if possible:
            raise ArithmeticError((n,possible))
    print('1 to 21 checked directly (1 linear).')
    covered = 21
    for group in GROUPS:
        a,b = check_group(group,args.quick)
        if a > covered+1 or b < a:
            raise ArithmeticError((covered,a,b))
        print(f'{a} to {b} checked with {len(group)} primes.',flush=True)
        covered = max(covered,b)
    if covered < 56094:
        raise ArithmeticError(covered)
    print('Continuous coverage from 1 through',covered)


if __name__ == '__main__':
    main()
