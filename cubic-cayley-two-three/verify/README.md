# Ancillary files: Hamilton cycles in cubic Cayley graphs of (2,3)-generated groups

One folder per theorem. Each `verify.py` checks every finite step of that proof from the certificates beside it,
using only the Python 3 standard library; `verify.out` is its output. The other scripts build Hamilton cycles in
sample graphs and check every edge.

| Folder | Theorem | Checker | Certificates | End-to-end test |
|---|---|---|---|---|
| r1 | A | `verify.py` | `cuts.json`, `small.txt` | `assemble.py` |
| r2 | B | `verify.py` | `witness.json`, `words.txt` | `assemble.py` |
| r3 | C | `verify.py`, `small.py` (function `verify`) | `small.txt` | `samples.py` (uses `seam.py`) |
| r4 | D | `verify.py` (uses `explore.py` for tree enumeration) | none | `samples.py` |
| r5 | E | `verify.py` | in the script | `sample.cpp` (C++17), fed by `sample.py`: `python3 -B sample.py \| ./sample` |

Run from inside each folder: `python3 verify.py`. Build the C++ test with `c++ -O2 -std=c++17 sample.cpp -o sample`.
`independent/` holds checks written separately from these programs (see its README).
