# Why some tree series invert to their own mirror image

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The three plane trees with four vertices in which a vertex with one child has a leaf as that child, beside the statement that their generating function F inverts to minus F of minus x, explained by one sign-reversing involution for every F = x + phi(xF)"></p>

<p align="center"><b>The generating function F of Stanley's plane trees has compositional inverse −F(−x), a case of Parker's Inversion Theorem (1993); here it is written out, with a new bijection placing Stanley's trees in the Schröder case.</b><br><sub>Stanley, Additional Exercises for Enumerative Combinatorics, Chapter 6, Problem 2(b) [5-]: "Is there some simple combinatorial explanation for this, and can the phenomenon be generalised?"</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Count plane trees in which a vertex with exactly one child must have a leaf as that child: $`F(x) = x + x^{2} + x^{3} + 3x^{4} + 7x^{5} + 19x^{6} + \cdots`$. Stanley observes that the compositional inverse of $`F`$ is $`-F(-x)`$, the same series with alternating signs, and asks for a combinatorial explanation and a generalisation.

Both are contained in Parker's Inversion Theorem (PhD thesis, Brandeis, 1993, Theorem 1.8), once it is specialised: for any set of links, trees whose links lie in the set are inverted by the signed trees whose links lie in the complement, by a sign-reversing involution. Write each node type with $`k`$ slots as a letter of degree $`2k`$ whose children in odd places are leaves; then the trees with links in that set satisfy $`\beta = x + \varphi (x\beta )`$, which is $`F`$, and the complement gives $`-F(-x)`$. So $`F(-F(-x)) = x`$ for every series $`F = x + \varphi (xF)`$ with $`\varphi \in t\cdot \mathbb{N}[[t]]`$. This note writes the specialisation down and gives the involution directly on the trees: a node is lifted from the inner layer to the outer one or lowered back, passing down to the first place where something can move.

What is new is Section 5: an explicit bijection, splitting a tree at its root, showing that Stanley's trees are the case $`\varphi = C`$, the large Schröder series. The identity $`F = x + C(xF)`$ was stated by Somos in OEIS A078481 (2005) without a combinatorial proof; this gives one. Conversely, every series $`F \in x + x^{2}\cdot \mathbb{Q}[[x]]`$ with the mirror property has the form $`F = x + \varphi (xF)`$ for a unique $`\varphi \in t\cdot \mathbb{Q}[[t]]`$ (Cheon, Jin, Kim and Shapiro; Burstein and Shapiro), so the involution covers every case where that `φ` has nonnegative integer coefficients.

Prior work: the general involution is Parker's Inversion Theorem specialised (Burstein and Shapiro, J. Integer Seq. 2022, Section 6, point to it); the identity for Stanley's trees is Somos's (OEIS A078481, 2005); Phulara and Shapiro (2017, Theorem 14) give a tree model for such series as a counting statement; the algebraic characterisation of pseudo-involutions is cited as Theorem 8. New here: the bijection of Section 5, a combinatorial proof of Somos's identity.

Note v1, 29 November 2026: a known result written out, with a new bijective proof of one identity; released on GitHub only (no Zenodo record). Not peer reviewed; released before the author's line-by-line reading.

AI use: the involution of Section 4 was found by OpenAI's Codex (GPT-6.1), from a brief prepared with Claude. Claude Opus 5.5 (Anthropic) found the decomposition of Section 5 that makes Stanley's trees a family of this kind, checked the involution, wrote the first verification programs and the Lean formalisation, and drafted the note. Codex checked the whole proof independently, wrote the second verification program from the paper alone, and refereed the note, finding the prior work of Parker, Somos, and Phulara and Shapiro. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `inverse.tex` and `inverse.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure and refuses to run under `python3 -O`.
  - `check_involution.py` with `phitrees.py` (Claude): the involution on every object of size at most 7 for $`\varphi = t`$, $`t + t^{2}`$, $`2t`$ and the Schröder case.
  - `schroeder_bij.py` (Claude): the root decomposition $`D = U + U\times D + D\times D`$ is a bijection for trees with at most 10 vertices.
  - `codex_check.py` (Codex, written from the paper alone, shares no code with the others): every class generated independently; for sizes up to 11 and eight choices of `φ`, the involution preserves size, reverses sign and fixes only the single atom; `Ψ`, its iteration into Schröder records and the correspondence of Theorem 7 are bijections; the series identities to degree 24.
  - `run_all.py`: runs all three.
  - `mutants/claims.toml` with `mutate.py`: ten false variants of the claims; every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: Sections 4 and 5, from the involution to Theorem 7, standard axioms only; Theorem 7 is formalised as an equality of counting series, with the record bijection `iter_bij`, but the final recursive correspondence between admissible trees and `φ`-trees is not formalised as a map. Theorem 8 is cited and not formalised. `lean/README.md` maps the Lean names to the paper.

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
