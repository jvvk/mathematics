# Colouring and orienting the prism: direct proofs of two formulas

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The prism graph C₆ x K₂ with a proper 3-colouring, beside the chromatic polynomial of the prism and its number of acyclic orientations"></p>

<p align="center"><b>The prism Cₙ × K₂ has χ(q) = (q²−3q+3)ⁿ + (q−1)(3−q)ⁿ + (q−1)(1−q)ⁿ + q²−3q+1 proper colourings and 7ⁿ − 2·4ⁿ − 2ⁿ⁺¹ + 5 acyclic orientations, and here are direct combinatorial proofs of both.</b><br><sub>Stanley, Additional Exercises for Enumerative Combinatorics, Chapter 4, Problem 7(b) [5-]: direct combinatorial proofs.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The prism $`L_{n} = C_{n} \times K_{2}`$ is two $`n`$-cycles joined by $`n`$ rungs. Its chromatic polynomial is classical (Biggs, Damerell and Sands, 1972, from a recurrence; transfer matrices are the usual modern route), and its number of acyclic orientations follows by Stanley's theorem $`\alpha (L_{n}) = \chi (-1)`$ (the prism has $`2n`$ vertices, so no sign). Stanley's Problem 7(b) asks for direct combinatorial proofs of both.

For orientations, the note shows that an orientation is acyclic exactly when it has no directed square and no directed cycle winding round the prism. Square-free orientations number $`7^{n} + 1`$ by a parity count of rung changes; those winding both ways number `4`; and those winding forwards number $`4^{n} + 2^{n}`$, by a reduction to labelled rings and a count of their colourings arc by arc (Proposition 4). For colourings, an inclusion-exclusion at each gap between columns sorts the terms into four types; words with a free gap give $`(q^{2}-3q+3)^{n} - (3-2q)^{n}`$ at once, and the rest reduce to proper colourings of cycles.

Prior work: the chromatic polynomial is due to Biggs, Damerell and Sands (1972) and the orientation count follows from it by Stanley's 1973 theorem; for $`q = 3`$ Christian Blatter gave an elementary count by closed walks (Mathematics Stack Exchange 280630, 17 January 2013). The direct proofs for every $`q`$ and for the orientation count are new.

Preprint v1, 28 November 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.24641511](https://doi.org/10.5281/zenodo.24641511), identical to this folder at the tag `prism-colourings-orientations-v1`. Hexagon: [2612.05643](https://hexagonmath.org/2612.05643).

AI use: Proposition 4 was proved by OpenAI's Codex (GPT-6.1), from a brief prepared with Claude: the reduction to rings (Lemma 5) and the block correspondence (Lemma 7) are its. Claude Opus 5.5 (Anthropic) found the rest (Lemmas 1 to 3, the arc count of Lemma 6, and the chromatic polynomial), wrote the first verification programs and the Lean formalisation, and drafted the note. Codex checked both halves of the proof independently, wrote the second verification program from the paper alone, and reviewed the note. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `prism.tex` and `prism.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure and refuses to run under `python3 -O`.
  - `orient.py` (Claude): all orientations for $`3 \le n \le 6`$; checks that acyclic orientations are square-free, and the counts $`7^{n} + 1`$ and `α`.
  - `direct_blocks.py` with `ring.py` (Claude): the block correspondence of Lemma 7 and its inverse for $`n \le 7`$.
  - `chrom_ie.py`, `lazywalk.py` (Claude): each step of the chromatic-polynomial proof against direct counts of colourings.
  - `codex_check.py` (Codex, written from the paper alone, shares no code with the others): all $`8^{n}`$ orientations for $`2 \le n \le 7`$ with acyclicity tested on the graph itself against the criterion of Lemma 1, orientation by orientation, the ring correspondence both ways, every count of Section 2, and the chromatic polynomial and its lemmas at $`q = 0, 1, \dots , 2n`$, which determines the polynomial for each $`n`$ checked.
  - `run_all.py`: runs all five.
  - `mutants/claims.toml` with `mutate.py`: twelve false variants of the claims; every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: the whole note, from Lemma 1 to both formulas, standard axioms only. The inclusion-exclusion over gap types is written there with matrices, one column-to-column matrix per type, and colourings counted as traces. `lean/README.md` maps the Lean names to the paper.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf prism.tex
```

`run_all.py` takes about a minute; the mutation suites several minutes each.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
