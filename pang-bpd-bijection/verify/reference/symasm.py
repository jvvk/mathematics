"""Symmetric ASMs, built row by row; entries below the diagonal are copied from earlier rows."""
from typing import List

def sym_asms(n: int):
    A: List[List[int]] = []
    def rows(col_sums, k):
        if k == n:
            if all(s == 1 for s in col_sums):
                yield [r[:] for r in A]
            return
        def build(j, row, last):
            if j == n:
                if last == 1:
                    yield row[:]
                return
            choices = (A[j][k],) if j < k else (0, 1, -1)
            for v in choices:
                if v == 1 and last == 1: continue
                if v == -1 and last != 1: continue
                s = col_sums[j] + v
                if s < 0 or s > 1: continue
                row.append(v)
                yield from build(j + 1, row, v if v != 0 else last)
                row.pop()
        for row in build(0, [], -1):
            A.append(row)
            yield from rows(tuple(col_sums[j] + row[j] for j in range(n)), k + 1)
            A.pop()
    yield from rows(tuple([0] * n), 0)
