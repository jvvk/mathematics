"""Check every distributed rectangle, including exhaustiveness of the size lists.
Use --native to also run the independent C checker and all three C++ bounds.
"""
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

from check import check, inventory
from six_bound import prove


def widths(area):
    return [w for w in range(1, math.isqrt(area)+1) if area % w == 0]


def run(*args, limit=25):
    result = subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE, timeout=limit)
    print(result.stdout, end='', flush=True)
    return result.stdout


def verify_rectangles(audit=None):
    for n, count in [(9, 1248), (11, 16094)]:
        expected = set(inventory(n))
        if len(expected) != count:
            raise ValueError('inventory count')
        if n == 9:
            prove(expected)
        area = n*count
        # Alternating steps right, down give an (n+1)/2 by (n+1)/2 box.
        eligible = [w for w in widths(area) if w >= (n+1)//2 and (n,w) != (9,6)]
        print(f'n={n} divisors up to sqrt(area) {widths(area)}', flush=True)
        for w in eligible:
            h = area // w
            name = f'../tilings/{n}-{w}x{h}.txt'
            if check(name, n, expected) != (w,h):
                raise ValueError('wrong dimensions')
            if audit:
                run(audit, name, str(n), str(w), str(h))
        print(f'PASS n={n}, all {len(eligible)} feasible sizes verified', flush=True)


def verify_bounds(temp):
    for n, count, w, total in [(9,1248,6,3725),(12,58937,6,204546),(14,805475,7,2764159)]:
        exe = temp / f'bound{n}'
        run('c++', '-std=c++17', '-O3', f'-DSIZE={n}', 'bound.cpp', '-o', exe)
        flags = ['--components'] if n == 9 else []
        out = run(exe, str(w), *flags, limit=120)
        area = n*count
        need = 2*area // w
        if (area % w or total >= need or
            f'pieces={count} no_placement=0\n' not in out or
            f'area={area} contact_bound={total} required={need} deficit={need-total}\n' not in out):
            raise ValueError('side inequality')
        print(f'n={n} divisors up to sqrt(area) {widths(area)}', flush=True)


if __name__ == '__main__':
    os.chdir(Path(__file__).resolve().parent)
    if sys.argv[1:] == ['--native']:
        signal.alarm(360)
        with TemporaryDirectory(dir=Path.cwd()) as tmp:
            path = Path(tmp)
            run('cc', '-O3', 'audit.c', '-o', path/'audit')
            verify_rectangles(path/'audit')
            verify_bounds(path)
    elif len(sys.argv)==1:
        signal.alarm(120)
        verify_rectangles()
    else:
        sys.exit('usage: python3 verify.py [--native]')
    print('All requested checks passed.')
