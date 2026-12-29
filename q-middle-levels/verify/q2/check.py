"""Standalone verifier for M_2(3). Uses only the Python 3 standard library."""
import signal
import sys
from math import prod
from pathlib import Path

def count(d):
    # Ordered independent d-tuples divided by ordered bases per d-space.
    return prod(128-2**i for i in range(d)) // prod(2**d-2**i for i in range(d))

def check(filename):
    seen = {3:set(), 4:set()}
    expected = {d:count(d) for d in seen}
    total = sum(expected.values())
    first = prev = None
    with open(filename, encoding='ascii') as f:
        for row in range(1,total+1):
            line = f.readline(256)
            if not line or len(line) == 256:
                raise ValueError(f'line {row} missing or too long')
            d = 3 if row%2 else 4
            nums = list(map(int,line.split()))
            if len(nums) != 2**d-1 or not all(1<=x<=127 for x in nums):
                raise ValueError(f'invalid length or vector on line {row}')
            V = frozenset(nums) | {0}
            if len(V) != 2**d or any(x^y not in V for x in V for y in V):
                raise ValueError(f'line {row} is not a {d}-space')
            if V in seen[d]:
                raise ValueError(f'repeated vertex on line {row}')
            seen[d].add(V)
            if row==1:
                first = V
            elif not (prev < V if d==4 else V < prev):
                raise ValueError(f'bad edge ending at line {row}')
            prev = V
        if f.read(1):
            raise ValueError('extra data after last vertex')
    if not first < prev:
        raise ValueError('bad closing edge')
    for d in seen:
        if len(seen[d]) != expected[d]:
            raise ValueError(f'incomplete level {d}')
        print(f'{len(seen[d])}/{expected[d]} distinct valid {d}-spaces')
    print(f'PASS: {total} strict containments including last to first')

if __name__ == '__main__':
    signal.alarm(60)
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('cycle-k3-q2.txt'))
