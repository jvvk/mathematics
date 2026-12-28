# Covering the plane by thin annuli

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="700" alt="Staggered columns of horizontal segments of length 2, with short vertical segments placed between alternate levels of each column, beside the ends of the horizontal segments."></p>

<p align="center"><b>Thin annuli can cover the plane with density 46π/(44 + √483 + √43) ≈ 1.99233 in the limit, below the conjectured optimum 1.99542,<br>and every covering by sufficiently thin annuli has density at least 1.01.</b><br><sub>Answers the optimality question of <a href="https://mathoverflow.net/q/398390">MathOverflow 398390</a> and <a href="https://math.stackexchange.com/q/4035664">Mathematics Stack Exchange 4035664</a>; the limiting density itself remains open</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let D(ε) be the least density of a covering of the plane by translates of the closed annulus with radii 1 − ε and 1.
In 2021 RavenclawPrefect gave a construction with limsup D(ε) ≤ π√(51√17 − 107)/16 ≈ 1.99542 as ε → 0, asked whether it is optimal, and had no lower bound above 1 uniform in ε.

**Theorem 1.** For every 0 < b ≤ 1/2, limsup D(ε) ≤ 2π(1 + b)/(2 + √(1 − b²) + √(2b − b²)). At b = 1/22 this is 46π/(44 + √483 + √43) = 1.99233…, so the conjectured value is not optimal.

**Theorem 2.** For 0 < ε ≤ 10⁻⁴, every covering of the plane by translates of the annulus has density at least 1.01.

The picture shows the construction: horizontal segments of length 2 in staggered columns, slightly further apart than in the asker's construction, and one short vertical segment (drawn longer than its true length) serving the two small gaps beside the ends of neighbouring segments. Rows of annuli whose centres run densely along these segments cover the plane.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25732711](https://doi.org/10.5281/zenodo.25732711). Hexagon: [2612.10666](https://hexagonmath.org/2612.10666). Prepared with AI assistance: OpenAI's Codex found the construction and the proof of Theorem 2, and Anthropic's Claude checked both proofs, wrote the Lean proof and drafted the text (details in the paper's acknowledgement). The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 3 (every point is at distance 1 from the segment system), the covering by sampled annuli, the periodic structure and count of the centres, the density inequality and the numbers at b = 1/22 | proved in the paper and **formalised in Lean 4 with Mathlib**, standard axioms only (the covering, the containment of the centres in a finite set plus a lattice, the bound on that set's size, and the algebraic inequality for count × annulus area / cell area); 12 planted false variants all rejected. The definition of density and the limit ε → 0 are not formalised |
| The construction at b = 1/22 | also tested by `verify/check.py` on a fine grid over one period, sharing no code with the Lean; the same grid procedure finds a gap when the columns are widened by 0.3% |
| Theorem 2 (lower bound) | proved in the paper, **not formalised**. The proof (found by Codex) was checked line by line by Claude Opus and Claude Fable and reviewed by a Codex referee; the author has not checked it independently. Its final rational inequality at ε = 10⁻⁴, δ = 10⁻² is recomputed exactly by `verify/check.py` |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: `check.py` and its output `check-output.txt`.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce

Requirements: Python 3.11 or later with numpy, and a LaTeX installation.

```
set -e -o pipefail
cd verify
python3 check.py | diff - check-output.txt      # a few seconds; stops on any failure
cd ../paper
latexmk -pdf note.tex
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
