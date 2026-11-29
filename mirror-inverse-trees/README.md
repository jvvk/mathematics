# Why some tree series invert to their own mirror image

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The three plane trees with four vertices in which a vertex with one child has a leaf as that child, beside the statement that their generating function F inverts to minus F of minus x, explained by one sign-reversing involution for every F = x + phi(xF)"></p>

<p align="center"><b>The generating function F of Stanley's plane trees has compositional inverse −F(−x), and one sign-reversing involution explains this for every series F = x + φ(xF).</b><br><sub>Stanley, Additional Exercises for Enumerative Combinatorics, Chapter 6, Problem 2(b) [5-]: "Is there some simple combinatorial explanation for this, and can the phenomenon be generalised?"</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Count plane trees in which a vertex with exactly one child must have a leaf as that child: `F(x) = x + x² + x³ + 3x⁴ + 7x⁵ + 19x⁶ + ⋯`. Stanley observes that the compositional inverse of `F` is `−F(−x)`, the same series with alternating signs, and asks for a combinatorial explanation and a generalisation.

This note gives both. For any series `φ` with nonnegative integer coefficients, the solution of `F = x + φ(xF)` counts a family of trees built from node types, and the objects counted by `F(G(x))`, with `G(x) = −F(−x)`, carry signs. A single rule pairs them up with opposite signs, leaving one object of size 1: a node is lifted from the inner layer to the outer one or lowered back, passing down to the first place where something can move. So `F(−F(−x)) = x` for every such `φ`. Stanley's trees are the case `φ = C`, the large Schröder series, by an explicit bijection that splits a tree at its root. Conversely, every series with rational coefficients and the mirror property has the form `F = x + φ(xF)` for a unique `φ` (Cheon, Jin, Kim and Shapiro; Burstein and Shapiro), so the involution covers every case where that `φ` has nonnegative integer coefficients.

Prior work: the algebraic characterisation of such "pseudo-involutions" is known and is cited as Theorem 8. The involution and the bijection for Stanley's trees are new.

Preprint v1, 28 November 2026, not peer reviewed; released before the author's line-by-line reading. Zenodo: ZENODO_LINE

AI use: the involution of Section 4 was found by OpenAI's Codex (GPT-6.1), from a brief prepared with Claude. Claude Opus 5.5 (Anthropic) found the decomposition of Section 5 that makes Stanley's trees a family of this kind, checked the involution, wrote the first verification programs and the Lean formalisation, and drafted the note. Codex checked the whole proof independently, wrote the second verification program from the paper alone, and refereed the note. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `inverse.tex` and `inverse.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure and refuses to run under `python3 -O`.
  - `check_involution.py` with `phitrees.py` (Claude): the involution on every object of size at most 7 for `φ = t`, `t + t²`, `2t` and the Schröder case.
  - `schroeder_bij.py` (Claude): the root decomposition `D = U + U×D + D×D` is a bijection for trees with at most 10 vertices.
  - `codex_check.py` (Codex, written from the paper alone, shares no code with the others): every class generated independently; for sizes up to 11 and eight choices of `φ`, the involution preserves size, reverses sign and fixes only the single atom; `Ψ`, its iteration into Schröder records and the correspondence of Theorem 7 are bijections; the series identities to degree 24.
  - `run_all.py`: runs all three.
  - `mutants/claims.toml` with `mutate.py`: ten false variants of the claims; every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: Sections 4 and 5, from the involution to Theorem 7, standard axioms only. Theorem 8 is cited and not formalised. `lean/README.md` maps the Lean names to the paper.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf inverse.tex
```

`run_all.py` takes about a minute; each mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
