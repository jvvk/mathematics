# A periodic twelve-fold tiling by the Spectre

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/748c75ff013f33057710b769112285f3a525f932/assets/spectre.svg" width="760" alt="A periodic twelve-fold tiling by the Spectre"></p>

<p align="center"><b>The Spectre tiles the plane only non-periodically, but 54 rotated and translated copies, repeated by a lattice, cover almost every point exactly 12 times: a periodic 12-fold tiling, with no reflections.</b><br><sub>Question answered · straight Spectre in Lean; curved Spectres by the same certificate</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The Spectre of Smith, Myers, Kaplan and Goodman-Strauss ([Combinatorial Theory 4(2), 2024](https://doi.org/10.5070/C64264241)) tiles the plane by rotations and translations, and every such tiling is non-periodic. Andrew Bayly asked on MathOverflow ([question 516016](https://mathoverflow.net/q/516016)) whether it admits a periodic $`n`$-fold tiling for some $`n > 1`$, in which almost every point lies in exactly $`n`$ tiles.

- **Theorem 1.** Yes, with $`n = 12`$: the tiles $`\zeta^r S + x a + y b + \lambda`$, $`\lambda \in \Lambda = \mathbb{Z}v + \mathbb{Z}w`$, for 54 triples $`(r, x, y)`$ listed in the paper ($`\zeta = e^{\pi i/6}`$). It holds for the straight-edged $`\operatorname{Tile}(1,1)`$ and for every curved Spectre of the common-curve family. No reflections are used, the 54 placements per period cell are distinct, and for the straight-edged Spectre no two tiles coincide (the paper proves this from the polygon's lack of rotational symmetry; for a curved Spectre it holds whenever the tile has no rotational symmetry); generic translates give every multiplicity $`12m`$.
- **Lemma 2**, the certificate: the 756 edges of one period cell cancel in 378 oppositely oriented pairs modulo `Λ`, a finite check in `ℤ[ζ]`. That makes the covering number constant; comparing areas, $`54 (3 + 3\sqrt 3) / (27/2)(1 + \sqrt 3) = 12`$.

Whether some $`1 < n < 12`$ is possible is open.

Preprint v2, 20 November 2026 (v1: 20 October 2026), not peer reviewed. Zenodo: [doi:10.5281/zenodo.24406775](https://doi.org/10.5281/zenodo.24406775), identical to this folder at tag `spectre-twelve-fold-v2`. Hexagon: [2612.02637](https://hexagonmath.org/2612.02637). For the straight-edged Spectre the theorem is formally verified in Lean 4 (`lean/`, standard axioms only); for curved Spectres the edge-record certificate is kernel-checked and the step to constant coverage (Green's theorem for a piecewise smooth Jordan domain, proved in Section 3 of the paper) is not formalised. The construction was found with OpenAI Codex and the Lean formalisation and checks were written with Claude (Anthropic), as described in the paper's acknowledgements; the author is responsible for the content.

**Version 2** (20 November 2026, tag `spectre-twelve-fold-v2`): deposited on Zenodo, with the DOI recorded in the paper; the acknowledgements name Codex as AI reviewer of v2. After its report: cites the MathOverflow answer of 16 October 2026 as the first announcement; the curved family assumes a piecewise smooth edge curve, and the area identity and constant coverage for curved Spectres are proved by Green's theorem; the paper proves that no two tiles of the straight-edged Spectre coincide; the Lean mutation harness runs controls and accepts only an elaboration error at or after the mutated line (parse, import and resource errors and timeouts are inconclusive), and the README checks the Python mutant's output. The straight-Spectre theorem and its Lean proof files are unchanged.

## Contents

- `paper/`: `spectre-twelve-fold.tex`, `spectre-twelve-fold.pdf`, and `coverage_map.png` (Figure 2, written by `verify/coverage_map.py`).
- `verify/`:
  - `certificate.json`: the 54 placements $`[r, x, y, 1]`$ and the matrix $`K`$.
  - `verify.py`: exact check in integer arithmetic, standard library only: the kernel of $`K`$, the 378 + 378 curved-edge records, both areas, and the multiplicity 12. Under a second.
  - `recheck_cover.py`: independent of `verify.py`: builds the straight 14-gon in floating point, adds every lattice translate near each sample point, and counts tiles at 20,000 random points of a period cell by the even-odd rule; all counts must be 12. About a minute. `MUTANT=1` drops one placement and must end in `FAIL`.
  - `coverage_map.py` (numpy, matplotlib): counts a curved Spectre over a 700 × 514 grid of four period cells (all 359,800 counts are 12) and draws Figure 2. An illustration, not a proof.
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0; `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, `scripts/mutants.py` runs the mutation tests.

## Reproduce

```
cd verify && python3 verify.py && python3 recheck_cover.py && { MUTANT=1 POINTS=300 python3 recheck_cover.py > mutant.out; test $? -eq 1 && test "$(tail -1 mutant.out)" = FAIL; }   # the mutant must exit 1 with final line FAIL
cd ../paper && latexmk -pdf spectre-twelve-fold.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
