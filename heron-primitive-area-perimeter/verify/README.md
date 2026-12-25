# verify/

| Command | Checks | Time |
|---|---|---|
| `python3 -I certificate.py` | every finite claim of the paper, section by section, in exact integer arithmetic (standard library): the identities of Proposition 1, Remark 1 and Lemma 2; Proposition 1 on the grid 2 ≤ m < 60; the example (2, 1) and that 98 is the least perimeter with three primitive triangles sharing an area; the seed, its gcd table, the five triangles, P₀ and the area; the roots modulo 31 and 71; the three exact counts of Section 5 (divisor enumeration) and the bounds on M; the curve model (1) and its discriminant | under 1 s |
| `python3 -I recheck.py` | the same claims by a different route, sharing no code: identities symbolically in sympy, counts by a scan over every smallest coordinate with bisection, the seed recomputed from the factored forms | about 1 s (needs sympy) |
| `gp -q order.gp` | the seed B₀ lies on the cubic model, has infinite order, canonical height 48.66 | about 1 s |
| `gp -q audit.gp` | Lemma 2 and the seed again in PARI/GP, and the order of B₀ | about 1 s |
| `gp -q remark1_rank.gp` | Remark 1: the quartic has rank 1 and the point (4/3, 25/9) | about 1 s |
| `sh check.sh` | all of the above; prints `ALL CHECKERS PASSED` | a few seconds |
| `python3 -I mutate.py mutants/certificate.toml`, `... mutants/recheck.toml` | planted errors: 13 in the certificate, 8 in the recheck, each must be rejected (last runs in `mutants/*-run.txt`) | under a minute (Python 3.11+) |

Every script refuses to run under `python -O`, since its checks are `assert` statements.
