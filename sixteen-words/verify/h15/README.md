# No fourteen words cover length 15: H(15,5) >= 15

Two exhaustive searches that share no code. Both exclude every cover of length 15 by 14 or fewer words of length 10.
Method: paper, Section 4.

## The first search (`split.cpp`)

Removes the two forced constant words, keeps the 22,880 inputs with 6 to 9 ones, enumerates the exact set of two-run
words in a putative cover (one representative under complement and reversal), then branches with disjoint-domain
pruning and exact tests for the last two or three words. The size-14 run is split into two halves by job index at
depth six; the two halves must report the same job count.

```
clang++ -std=c++17 -O3 -mcpu=native split.cpp -o split
./split 14 4400 0 2 part0.log      # about 40 minutes on one core
./split 14 4400 1 2 part1.log      # the other half; can run at the same time
./split 12 280 0 1 r12.log         # seconds: excludes 12
```

`part0.log`, `part1.log`: the size-14 runs (each ends `EXCLUDED size <= 14 part k of 2 jobs 92474`).
`audit.cpp` (includes `split.cpp`) compares all 23,429,120 incidences with a greedy-matching recomputation; `audit.log`.
`test_split.py` tests the search routine against direct enumeration on small set systems; `test_split.log`.
A timeout, abort or reported possible cover never counts as an exclusion.

## The independent search (`independent/`)

Written separately to check the claim: generates subsequences from all C(15,10) position sets, keeps all eight
two-run constraints, and searches with failure witnesses at every budget, without packing or sampling.

```
cd independent
clang++ -std=c++17 -O3 -mcpu=native independent.cpp -o independent
./independent 12 0 1 > independent12.txt
./independent 13 0 1 > independent13.txt
./independent 14 0 2 > independent14-0.txt    # about 25 minutes
./independent 14 1 2 > independent14-1.txt    # about 31 minutes
python3 independent_test.py                    # differential tests; writes independent_test.cpp
```

Each output ends `excluded <= K part ...`. `comparison.txt` records that a rerun of the first search reproduced its
logged checkpoints, paths and node counts exactly.

The 16-word cover (the upper bound) is checked by `../verify15.py` and `../recheck/recheck_sym.py`.
