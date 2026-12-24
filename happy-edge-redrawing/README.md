# A happy edge is never redrawn

<!-- visual:start -->
<p align="center"><b>In a shortest sequence of single-edge redrawings between two plane drawings, an edge drawn the same way in both is never moved.</b><br><sub>Answers a question · in Lean (analytic and combinatorial steps)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Fix the vertex positions of a graph and two plane drawings `R` and `B`. A redrawing step replaces the curve of one edge by any other curve, provided the drawing stays plane. Goetze, Sommer and Ueckerdt ([arXiv:2612.11306v1](https://arxiv.org/abs/2612.11306v1), Question 4.2, "Happy Edge Property") asked whether an edge drawn identically in `R` and `B` is ever redrawn in a shortest such sequence. This paper shows it never is. Any sequence that redraws such an edge `m` times can be replaced by one that keeps the edge fixed, redraws the other edges in the same order, and is exactly `m` steps shorter (Theorem 1). Every shortest sequence therefore leaves every happy edge untouched (Corollary 2).

The proof puts the two endpoints of the happy edge at the poles of the sphere and unrolls longitude into an infinite strip. An edge not incident to either pole can be redrawn only while the current curve of the happy edge joins the poles. So its curve never acquires a net turn around them (Lemma 3), and its lift to the strip starts and ends in the central band. One homeomorphism of the whole strip into the sphere slit along the happy edge then carries every curve of the sequence across at once. It is the identity near every vertex and every curve of the sequence that already avoids the happy edge, so the drawings `R` and `B` do not move, and curves that were disjoint stay disjoint however many of them cross the happy edge at the same time.

Preprint v1, 12 December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25134716](https://doi.org/10.5281/zenodo.25134716), identical to this folder at tag `happy-edge-redrawing-v1`. Hexagon: [2612.04900](https://hexagonmath.org/2612.04900). The author used AI tools in this work: the proof of Theorem 1 was found by Codex (OpenAI, model gpt-6.3-astra); Claude Opus 5.5 (Anthropic) checked it step by step, wrote the paper and the Lean formalisation; Codex also refereed the paper. The author is responsible for its content.

## Contents

- `paper/`: `main.tex` and `main.pdf`.
- `lean/`: a Lake project pinned to Lean 4.36.0 and Mathlib v4.36.0. `LeanProofs/HappyEdge/` proves the properties of the compression map (identity on the band, range, strict monotonicity, explicit inverse, joint continuity), the endpoint lemma behind Lemma 3 for any covering map and simply connected subset, the margin `b(x)` and the compressed map `F` (agrees with the covering map on the band, preserves modulus, is injective, avoids the slit), the pointwise pull-back of common points through the injective map `F` (used in Lemma 4(3),(4)) and the step count `L - m`. The tameness of plane arcs (Moise) and the behaviour of lifts at the poles are cited or argued in the paper and are not formalised. `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, and `scripts/mutants.toml` holds the mutation tests.

## Reproduce

```
cd paper && latexmk -pdf main.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
python3 -I scripts/mutate.py scripts/mutants.toml    # optional: 12 mutants, about 50 minutes (pre-release run: runs/mutation-summary.txt)
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE). `lean/PaperLib/` holds unchanged files from google-deepmind/formal-papers under the Apache License 2.0 (`lean/NOTICE`, `lean/LICENSES/`); the proofs here do not import them.
