# Tighter bounds for symmetric rendezvous on four locations

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Number line of bounds on M4: Du's interval, the new narrower interval, and two dashed ceilings on Du's certificate method"></p>

<p align="center"><b>3.5211299 ≤ M4 &lt; 3.5569284, and no certificate on Du's history tree can prove more than 3.5543206.</b><br><sub>Partial progress on the symmetric rendezvous problem on four locations (the Mozart café problem).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Two players each visit one of four locations per day, following the same randomised rule, with no common labelling of the locations; the game ends when they choose the same location. Let $`M_4`$ be the least expected meeting day, counting the first day as day one. Du proved $`3.520020\le M_4<3.562128`$, and Long's public drafts lowered the upper end to $`3.560951`$.

**Theorem 1.1.** $`\tfrac{42253559}{12000000}\le M_4<\tfrac{8642218548713593653140190754107302755}{2429685841137956067665655775020875756}`$, that is $`3.5211299\le M_4<3.5569284`$.

**Theorem 1.2.** For certificates of Du's form on his 6,298-leaf history tree: with Du's prefix plan and continuation charges, none proves more than $`M_4\ge 3.5224437`$; with any prefix plan and any valid continuation charges, none proves more than $`M_4\ge 3.5543206`$.

The upper bound uses one observation: in a round of three days where each player either waits or tours the other three locations, a failed round tells each player that the other made the same choice, so both can switch rules together. The lower bound refines Du's certificate on the histories that open with neither a wait nor a tour. The exact value of $`M_4`$ remains open.

Preprint, 17 December 2026, not peer reviewed; partial progress on an open problem. Zenodo: [doi:10.5281/zenodo.25462819](https://doi.org/10.5281/zenodo.25462819), identical to this folder at the tag `fokkink-rendezvous-k4-v1` (version 1, [doi:10.5281/zenodo.25340428](https://doi.org/10.5281/zenodo.25340428), holds the same paper and checks, with the data as text files). Hexagon: [2612.03529](https://hexagonmath.org/2612.03529).

AI use: OpenAI's Codex found the two-stage upper-bound strategy, the lower-bound certificate and the obstruction law of Theorem 1.2(2), and wrote the first set of verification scripts. Anthropic's Claude (Opus 5.5) searched the literature, found the witness law and proved Theorem 1.2(1), ran the numerical experiments, wrote the second, independent set of verification programs and their mutation tests, and wrote the paper. The author directed the work and is responsible for the content.

## Contents

- `paper/`: `rendezvous-k4.tex` and `rendezvous-k4.pdf` (ten pages).
- `verify/`: `README.md` lists every script with what it checks and how long it takes. Two independent sets in exact arithmetic: `upper/`, `lower/`, `coupling/` and `du_plan_ceiling.py` (the first set, with C++ helpers and the certificate data `planes.npz`, `tangents.npz`), and `recheck.py`, `lower_recheck.py`, `limits_recheck.py` (the second set, sharing no code). `lower_recheck.py` rejects 8 statement mutants (`mutants_lower_recheck.toml`, run with the included `mutate.py`; logs in `mutation-logs/`). `numerics/` holds the floating-point experiments behind Table 2 (not proofs).

## Reproduce

The lower-bound scripts read two data files from Du's public archive ([mozart-cafe-verification v1.0.0](https://github.com/Duke1968/mozart-cafe-verification/releases/tag/v1.0.0); each script checks its SHA-256 and runs none of its code). Needs Python 3.11+ with NumPy and a C++17 compiler with signed 128-bit integers.

```
cd verify
python3 upper/verify.py                      # upper bound, 6 s
python3 lower/verify.py DU_ZIP               # first plane certificate, 50 s
python3 coupling/global_check.py DU_ZIP      # lower bound 42253559/12000000, 20 s
python3 du_plan_ceiling.py DU_ZIP            # Theorem 1.2(1), 2 min
python3 -I recheck.py DU_ZIP                 # independent: upper counts, Theorem 1.2(1)
python3 -I lower_recheck.py DU_ZIP           # independent lower bound, 2.5 min, ~8 GB
python3 -I limits_recheck.py DU_ZIP          # independent Theorem 1.2(2)
DU_ZIP=/abs/path/Mozart_Cafe_arXiv_Submission_Full.zip python3 -I mutate.py mutants_lower_recheck.toml
```

The paper's Section 6 describes the Hexagon layout, where the data are text files rebuilt by `anc/restore.py`; this folder stores them directly as `.npz`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
