# Fibonacci transitions from lattice fronts in disk-stacking phyllotaxis

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Spread of log diameter over the triangles of each stage, stages 1 to 27, from the regular (1,2) lattice front at bearing 0.45, for rates h = 0.08, 0.05 and 0.02. All three runs are clean monotone Fibonacci sequences, but the spread grows slowly; one stage is log phi, about 0.48, wide."></p>

<p align="center"><b>From the regular (1,2) lattice front, the disk stack makes N monotone Fibonacci transitions once the rate of diameter decrease is below 10⁻⁸/F<sub>N+4</sub>; at the rates 2/25, 1/20 and 1/50 a certified computation shows that the stages eventually overlap.</b><br><sub>Finite form of the Golé–Dumais–Douady monotone scenario for lattice fronts · computer-assisted (MPFR) breakdown</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Disks are stacked on a cylinder, each new disk at the lowest position above the current front where it touches two disks and overlaps none, with diameters decreasing linearly in height at a rate $`h`$. A Fibonacci transition is *monotone* when every up vector of the front splits once by a triangle, with only rhombi in between and no pentagon. Golé, Dumais and Douady (Acta Soc. Bot. Pol. 85, 2016, p. 29) expected that a regular enough front and a slow enough rate give the monotone scenario, or at least the golden-ratio scenario, for any given number of primordia. Starting from the regular front $`F(\beta,0)`$ with word $`DUU`$, $`0.40 \le \beta \le 0.52`$, this paper proves:

- **Theorem A (finite guarantee).** For every $`N \ge 1`$, if $`0 < h < 10^{-8}/F_{N+4}`$ the stack makes $`N`$ successive monotone Fibonacci transitions; every placement is a rhombus or a triangle, and the front after stage $`j`$ has $`F_{j+4}`$ vectors. The proof uses the classical fact that Euclidean circles with radius proportional to height are hyperbolic circles: two disks touch exactly when their centres are at hyperbolic distance $`2\,\mathrm{arsinh}(h/(2s))`$, $`s=\sqrt{1-h^2/4}`$, and a system of edge labels is preserved exactly by every move.
- **Theorem B (breakdown, computer-assisted).** At $`\beta = 9/20`$ the stack cannot complete $`230`$, $`700`$ or $`1430`$ consecutive monotone Fibonacci transitions at $`h = 2/25`$, $`1/20`$ and $`1/50`$: a triangle of one stage is forced below a triangle of the stage before. Whether some smaller rate works for every $`N`$ is open.
- **Theorem C (fixed-stage spread).** At $`\beta = 9/20`$, as $`h \to 0`$ the spread of $`\log d`$ over the triangles of stage 3, divided by $`h`$, has both $`2\sqrt3/7`$ and $`\sqrt3/2`$ as limit points, so no first-order drift law exists. The proof uses an interval-arithmetic computation of the limiting cut words (`verify/phase/`).
- **Conjecture D.** For $`\beta`$ near $`9/20`$ the number of consecutive monotone Fibonacci transitions is of order $`h^{-2}`$, supported by the measured drift of $`-\log d`$ between selected patches of the front at 25 rates.

These fronts have notch angles between 66° and 106°, so they lie outside the window $`60^\circ+\varepsilon_2`$ of the conjecture on p. 30 of Golé–Dumais–Douady whenever $`\varepsilon_2 \le 6^\circ`$; that conjecture, in the form where irregularity and rate are bounded separately, is the one the companion paper [phyllotaxis-irregularity](../phyllotaxis-irregularity) shows fails for nearly hexagonal fronts.

Preprint v1, 13 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25139583](https://doi.org/10.5281/zenodo.25139583), identical to this folder at tag `phyllotaxis-lattice-v1`. Hexagon: [2612.05428](https://hexagonmath.org/2612.05428). No part of the paper is formalised in Lean: Theorem A is proved by hand, Theorem C by hand together with an interval-arithmetic computation, and Theorem B is certified in MPFR with explicit error bounds and an automated checker. Two AI tools were used in this work under the author's direction (Codex, OpenAI, and Claude, Anthropic), as described in the paper's acknowledgements, and the author is responsible for its content.

## Contents

- `paper/`: `phyllotaxis-lattice.tex` (with the `sec_*.tex` and `app_*.tex` sections and the plotted data in `data/`) and `phyllotaxis-lattice.pdf`.
- `verify/`: the certificate programs for Theorem B with their outputs and checker, the formula, phase and drift checks, the independent Euclidean simulator, mutation suites for every checker, and the working notes of the proof rounds. `verify/README.md` maps each file to the result it supports.

## Reproduce

Requirements: a C++17 compiler, MPFR and GMP (the build line assumes Homebrew paths under `/opt/homebrew`), Python 3.11 or later (the mutation runner uses `tomllib`), and SymPy for `local_formulas.py`.

```
cd verify && python3 local_formulas.py && python3 seed_admissible.py
cd phase && python3 check_phase.py && python3 check_quantisation.py && cd ..
cd drift && python3 check_drift.py && cd ..
cd certificate
CUTOFF=1e-44  sh run_cert.sh cert.cpp  depth 209  210  350 35
CUTOFF=1e-140 sh run_cert.sh fast.cpp  depth 669  670  360 40
CUTOFF=674    sh run_cert.sh cert3.cpp Y     1399 1400 900 50 50 2048
cd ../../paper && latexmk -pdf phyllotaxis-lattice.tex
```

The Python checks take about a minute together. The certificate runs for $`h=2/25`$ and $`h=1/20`$ take minutes; the two runs for $`h=1/50`$ take about seven minutes each on a laptop. Each `run_cert.sh` exits 0 only if `check_cert.py` confirms every conclusion used in the proof. To compare the outputs with the recorded ones, set `OUT=<prefix>`; the recorded files have these SHA-256 checksums:

```
de2a19040fca435b424e2d82a711c7535366827bde82ab606d112a49a7c84038  cert-high.txt
6906c71230d74f8683f3573d419d4ac629b1b987f3a372ed0612bdb750b831b8  cert-low.txt
1051c6d8f3a011944bb761a8f4bf703d4abd46e8654e370f9670adeace29c1c5  fast-high.txt
1196b6ba81a289bb6ca6ea2eed2bdc5006ccc61ecb63a191e90c5e7e2fd869a7  fast-low.txt
aa290633e803c58888a4024d90b0fbf9dd98888ba2178bcc0c852842e20bcdf6  cert3-high.txt
4ae4c63f3c9e13f24bc545c79e47f75331356571e8478550161da2407cb99f2c  cert3-low.txt
```

Mutation tests (each suite plants wrong versions of the claims and requires every one to be rejected): `python3 mutate.py local_formulas_mutants.toml` and `python3 mutate.py seed_mutants.toml` in `verify/`, `python3 mutate.py mutants.toml` and `python3 mutate.py quantisation_mutants.toml` in `verify/phase/`, `python3 mutate.py mutants.toml` in `verify/drift/` and in `verify/certificate/` (about a minute per mutant there).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
