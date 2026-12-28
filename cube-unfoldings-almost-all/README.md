# Almost every unfolding of the high-dimensional cube tiles space

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A net of the cube with a number in each square, the six pairs of numbers it has to hit once each, and the tiling of the plane by the net and its half-turn."></p>

<p align="center"><b>Cut the boundary of the d-dimensional cube along ridges and unfold it. As d grows, the proportion of unfoldings that tile space tends to one.</b><br><sub>Almost all cases of O'Rourke's question (2021) · proved in Lean 4 · the question for every unfolding stays open</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The boundary of the d-dimensional cube consists of 2d facets. Unfolding it along a tree of facets gives a shape P made of 2d
unit cubes in dimension d - 1. The ordinary cube has 11 such nets, and each tiles the plane. Joseph O'Rourke asked on
MathOverflow ([question 392890](https://mathoverflow.net/q/392890)) whether every unfolding tiles, for every d.

- **Theorem 1.1.** As d tends to infinity, the proportion of spanning trees of the facet graph whose unfolding P tiles by
  translates of P and of its point reflection -P tends to one.
- **Theorem 1.2.** The same holds when each shape is counted once, up to symmetries of the cube. The number of shapes is
  (1 + o(1)) exp(-1 + e^-2/2 + e^-4/4) (2d)^(2d-2) / (2^d d!).
- **Theorem 1.3.** Almost every unfolding has an affine labelling of its cells modulo 4d that meets each pair {z, -1-z}
  exactly once. This gives the tiling.
- **Known before.** Every unfolding tiles for d = 4 (Firsching), d = 5 (Firet) and d = 6 ([this
  repository](../cube-unfoldings-tile-space)). The formula in Theorem 1.2 was predicted by Alex Gunning in 2022; the proof is
  new. The method, absorption, is established; the closest parallel is Jonathan Dumas's proof that almost all trees are
  graceful.
- **Not shown.** The theorems say nothing about any particular unfolding, and give no usable bound on d. Whether every
  unfolding tiles is open.

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25691695](https://doi.org/10.5281/zenodo.25691695), the folder at tag
`cube-unfoldings-almost-all-v1`. Hexagon: [2612.09437](https://hexagonmath.org/2612.09437). The proof was found by GPT-6.3 Astra (OpenAI); the formal proof was
written by Claude Opus 5.6 (Anthropic). The paper's last section gives the details.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1.1, 1.2 and 1.3 | Lean 4 with Mathlib; no `sorry`, only the axioms `propext`, `Classical.choice`, `Quot.sound` |
| The printed proof | Read in full by three AI systems, one of which found it; the gaps they found have been closed. The formal proof takes a different route in places (Section 13), so it proves the theorems and not every printed lemma. No human specialist has checked it |
| Shapes up to symmetry are the same as polycubes up to isometry (Section 12.1) | By hand, not formalised |
| The formal statements | 26 altered statements and definitions in `lean/scripts/mutants.toml`, each rejected by the unchanged proofs |
| Example, switch identities, all shapes for d at most 4, Table 1 | `verify/check_paper.py`, with planted errors |

## Contents

- `paper/`: `almost-every.tex` (with `part1.tex` to `part3.tex`) and `almost-every.pdf`.
- `lean/`: the formal proof (Lean 4.36.0, Mathlib 4.36.0); see `lean/README.md`.
- `verify/`: `check_paper.py`, standard library only.

## Reproduce

```
cd paper && latexmk -pdf almost-every.tex
cd ../verify && python3 -I check_paper.py b091159.txt      # a few seconds
cd ../lean && python3 scripts/fetch_dumas.py               # fetches 14 files by J. Dumas, see lean/README.md
lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE`
at the root of the jvvk/mathematics repository. The 14 files by Jonathan Dumas that the formal proof uses are not included
and not covered by these licences.
