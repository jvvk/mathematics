# Trefethen's five-disk probability to twelve certified digits

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Five unit disks placed inside a disk of radius 3 so that no sixth fits, and the value 0.053156456539."></p>

<p align="center"><b>Unit disks are dropped uniformly at random into a disk of radius 3 until none fits.<br>The probability that exactly five fit is 0.053156456539 to twelve decimals: 0.05315645653918 &lt; p &lt; 0.05315645653939.</b><br><sub>Trefethen's ten-digit problem (2011) · <a href="https://mathoverflow.net/q/499508">MathOverflow 499508</a> · computer-assisted proof</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Disks of radius 1 are placed one after another in a disk of radius 3, each new centre uniform on the positions where the new disk fits, until none fits. Trefethen's essay *Ten digit problems* (2011) asked for the probability $`p`$ that exactly five disks are placed, to ten digits; his simulation gave $`p\approx0.053`$. Timothy Chow posted it as [MathOverflow 499508](https://mathoverflow.net/q/499508) (August 2025). Daniel Weber's answer the same day observed that some three-disk configurations force two more, but its value 0.057508 assumed equally likely placement orders, as Matthew Bolan pointed out. On 5 December 2026 Chow reported there that ChatGPT 5.6 Pro had reduced the problem to a five-dimensional integral and estimated $`p\approx0.05315646`$, uncertified and short of ten digits; Trefethen reported the same value on his blog.

**Theorem.** $`0.05315645653918 < p < 0.05315645653939`$, so $`p=0.053156456539`$ to twelve decimal places.

- Halving lengths, almost surely every centre lies strictly inside the unit disk, so every exclusion disk contains the centre of the big disk, so another disk fits exactly when some point of the boundary circle is free, and the state after three disks is described by arcs of the circle.
- Five disks are placed in two ways: two open gaps after three disks, or one open gap wide enough for two more. Each contribution is an integral over a unit cube with explicit integrands; the one place where a third disk changes the formula is split off as its own integral on an explicit sector.
- The four integrals are enclosed by tensor Gauss-Legendre rules whose remainders are bounded by interval Taylor arithmetic of degree 16, with certified nodes and explicit tail bounds.

Preprint v1, 29 December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25768535](https://doi.org/10.5281/zenodo.25768535). Hexagon: [2612.11560](https://hexagonmath.org/2612.11560). The answer gives the ten digits Trefethen asked for, and two more. It agrees with the Chow-ChatGPT estimate in all eight of its digits. The computation was done before we read that answer and the two reductions have not been compared step by step; what this note adds is a certificate, not the reduction to a low-dimensional integral. We know of no earlier certified enclosure, but Chow's linked derivation could not be read in full. Nothing here is formalised in Lean. The proof rests on the certificate alone; an independent simulation corroborates the value. The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found the reduction, the correction domain and the certificate; Anthropic's Claude (Opus 5.5) checked the geometry, reran the certificate, wrote the independent simulation and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` (4 pages), and `make_visual.py`, which draws `visual.svg`.
- `verify/`:
  - `REPORT.md`: the full derivation (geometry, the four integrals, error bounds), written by Codex.
  - `cert.cpp` with headers `iv.h`, `fast.h`, `cfast.h`, `gl.h`, `integrals.h`, `correction.h`: the certificate; `cert0.log` to `cert3.log` are its outputs for the four integrals. `lower.cpp` certifies an auxiliary area lower bound used in the correction domain (`lower.log`); the tail bounds are analytic (REPORT.md); `gl.py` certifies the Gauss nodes (`gauss.txt`). `certify.sh` runs all of it; `build` compiles one program.
  - `verify.py`: adds the four enclosures, errors and tails and checks the stated bounds and digits (`summary.log`). Run it with assertions enabled (not `python3 -O`). `mutants.toml` plants 3 tighter claims on the final margins (a lower bound raised, an upper bound lowered, a thirteenth digit), all rejected (`mutants.log`); they test the final check, not the quadrature.
  - `checks.sh`: uncertified cross-checks. Apart from `mathcheck.cpp`, whose failed MPFR comparisons stop the script, they print their results for comparison and do not fail on a discrepancy: `mc.cpp` (Monte Carlo), `direct.cpp` (ordinary quadrature with the switch evaluated pointwise), `polar.py` (area formulas against ray-by-ray integration on 1,158 configurations, 225 with the correction active), `mathcheck.cpp`, `sample.py`; `fine.cpp` and the `fine*.log` files are an earlier run of the certificate at the same cutoffs and tolerances (`python3 verify.py --fine`).
  - `sim.c`: an independent simulation sharing no code with the certificate, sampling each centre exactly uniformly on the admissible region; $`2\times10^8`$ trials give $`0.0531591\pm0.0000159`$; three trials hit the rejection cap and were counted as stopped, which moves the estimate by at most $`1.5\times10^{-8}`$ (`sim-a.log`, `sim-b.log`, `sim-pooled.log`). It corroborates the value and proves nothing.
- No `lean/` folder.

## Reproduce

```
cd verify && python3 verify.py && python3 mutate.py mutants.toml   # seconds: checks the logged enclosures
sh certify.sh   # rebuilds and reruns the certificate (needs clang with OpenMP and MPFR; about 5 minutes on 8 threads)
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
