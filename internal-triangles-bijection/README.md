# Internal triangles in triangulations of a polygon: a direct bijection

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A triangulation of the 9-gon with the internal triangle (2,5,7) shaded is sent by the bijection Phi to the word DUUDDDDDUDD, with three letters U and eight letters D"></p>

<p align="center"><b>Over all triangulations of a convex (n+2)-gon there are 2·C(2n−3, n−4) internal triangles in total. A bijective proof is implicit in Dershowitz and Zaks (1989); here is a different one, on the polygon itself.</b><br><sub>Stanley, Catalan Numbers, Additional Problem A5(b) [5-]: "Is there a direct bijective proof?"</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A triangle of a triangulation of a convex polygon is internal when none of its sides is a side of the polygon. Stanley's Problem A5 asks for the total number $`t(n)`$ of internal triangles over all triangulations of a convex $`(n+2)`$-gon. Part (a), $`t(n) = (n+2)C_{n-1} - 2C_n = 2\cdot C(2n-3, n-4)`$ for $`n \ge 4`$, is known; part (b) asks for a direct bijective proof of the binomial form. For the hexagon ($`n = 4`$) there are two internal triangles in all, one in each of the two triangulations made of a central triangle.

A bijective answer already exists, although it has not been stated in these terms: Dershowitz and Zaks (*Patterns in trees*, Discrete Appl. Math. 25, 1989, Section 3.4) count occurrences of a pattern in trees as $`C(t(r-u)+w, r-u)`$ by the cycle lemma, and in the binary-tree form of a triangulation a marked internal triangle is such a pattern with $`t = 2`$, $`u = 4`$, $`w = 5`$, giving $`C(2n-3, n-4)`$; rotating the pattern to the front of their cyclic sequences makes the count a bijection onto the same words. This note points that out, and gives a different bijection. A triangulation is read as a Dyck word by walking along the boundary. The dual path from the root edge to the marked internal triangle splits the triangulation into the regions it passes and five regions round the marked triangle; each region passed becomes an excursion of a bridge, and each of the five regions becomes a step down followed by its reflected Dyck word. The result is a word with $`n - 4`$ letters U and $`n + 1`$ letters D, and the side on which the path arrives gives the factor $`2`$. The inverse cuts a word at its last visits to each level and rebuilds the polygon from the inside out.

Prior work: the result itself (Stanley's part (a)); a bijection implicit in Dershowitz and Zaks (1989), specialised and compared with ours in `verify/dz_compare.py` (on the marked triangulations in which the triangle is reached from the right: for $`5 \le n \le 9`$ the two words agree on at most two marked triangulations of each size, no fixed reversal or letter exchange identifies the maps, and at $`n = 9`$ ours is a cyclic rotation of theirs for only 180 of the 3003). Shattuck (Integers 26 (2026), #A71, Section 2.1.2; arXiv:2512.07008) shows combinatorially that the same binomial counts certain valleys in Catalan words; the paper explains how that differs. A 2023 conference abstract by Martinjak and Mimica announces relations between alternating sign matrices and internal triangles and cites a preprint that could not be located; the abstract claims no answer to A5(b).

Note v1, 29 November 2026: a new bijective proof of a known result, released on GitHub only (no Zenodo record). Not peer reviewed; released before the author's line-by-line reading.

AI use: the bijection and its proof were found with Claude Opus 5.5 (Anthropic), which also wrote the first verification programs and the Lean formalisation and drafted the note. OpenAI's Codex (GPT-6.1) checked the proof independently, wrote the second verification program from the paper alone, and refereed the note, finding the prior work of Dershowitz and Zaks. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `internal.tex` and `internal.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure and refuses to run under `python3 -O`.
  - `triangulations_check.py` (Claude): counts internal triangles over all triangulations directly and compares with $`2\cdot C(2n-3, n-4)`$.
  - `polygon_bijection.py`, `polygon_inverse.py` (Claude): `Φ` on the polygon for $`n \le 11`$, and its inverse in both directions for $`n \le 10`$.
  - `bijection.py` (Claude): the same map on binary trees for $`n \le 11`$.
  - `codex_check.py` (Codex, written from the paper alone, shares no code with the others): generates the triangulations independently for $`n \le 12`$; checks that `Φ` lands in the stated words, is injective and onto, that both composites with the inverse are identities, the two walk lemmas, the examples and the counts.
  - `dz_compare.py` (Claude): the specialised Dershowitz–Zaks bijection; checks that it is a bijection onto the same words and counts where it agrees with ours, for $`n \le 9`$.
  - `run_all.py`: runs all six.
  - `mutants/claims.toml` with `mutate.py`: ten false variants of the claims; every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: a bijection on binary trees, a mirror variant of the paper's `Φ` (it uses the last-visit cut in its first-passage form, so the five Dyck words come before the bridge), and the count $`2\cdot C(2n-3, n-4)`$, standard axioms only. The passage from triangulations to binary trees is the classical bijection (Stanley, Catalan Numbers, Theorem 1.5.1), taken as given; the paper's Section 2 lemmas are not formalised. `lean/README.md` maps the Lean names to the paper.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf internal.tex
```

`run_all.py` takes about a minute; each mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
