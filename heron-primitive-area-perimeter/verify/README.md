# verify/

| Command | Checks | Time |
|---|---|---|
| `python3 -I certificate.py` | every finite claim of the paper, section by section, in exact integer arithmetic (standard library): the identities of Proposition 1, Remark 1 and Lemma 2; the constructed rows of Proposition 1 on the grid 2 ≤ m < 60 (integral, primitive, distinct); the fourth row and H* = 4 at (4, 3) (also in recheck.py); the example (2, 1) and that 98 is the least perimeter with three primitive triangles sharing an area; the seed, its gcd table, the five triangles, P₀ and the area; the roots modulo 31 and 71; the three exact counts of Section 5 (divisor enumeration) and the bounds on M; the curve model (1) on 200 random rational triples and its discriminant | under 1 s |
| `python3 -I recheck.py` | the same claims by a different route, sharing no code: identities symbolically in sympy, counts by a scan over every smallest coordinate with bisection, the seed recomputed from the factored forms, simple roots modulo 31 and 71, M > 3N₀, and the least perimeter 98 by a search over sides | about 2 s (needs sympy) |
| `gp -q order.gp` | the seed B₀ lies on the cubic model, has infinite order, canonical height 48.66 | about 1 s |
| `gp -q audit.gp` | Lemma 2 and the seed again in PARI/GP, and the order of B₀ | about 1 s |
| `gp -q remark1_rank.gp` | Remark 1: the quartic has rank 1 and the point (4/3, 25/9) | about 1 s |
| `gp -q ec_ray98.gp` | Section 1: at r = 60/343, E_c has rank 1 and carries the three triangles at P = 98 | about 1 s |
| `sh check.sh` | all of the above; fails unless each exits 0, prints its exact success line and no error; the GP scripts exit 1 on any failed test (GP's `error()` alone does not stop a script), then prints `ALL CHECKERS PASSED` | a few seconds |
| `python3 -I mutate.py mutants/certificate.toml`, `... mutants/recheck.toml` | planted errors: 13 in the certificate, 11 in the recheck, each must be rejected (last runs in `mutants/*-run.txt`) | under a minute (Python 3.11+) |

`certificate.py` and `recheck.py` refuse to run under `python -O`, since their checks are `assert` statements; run `mutate.py` with `-I`, never `-O`.
