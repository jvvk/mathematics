# A bijection for the Kreweras–Niederhausen triples of lattice paths (Stanley's Problem 235)

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: a walk around a circle of 10 positions, dashed before and solid after a two-bit exchange; after it the heights stay at least 1 up to half-way and at least 2 beyond, and the last visit to height 1 is exactly half-way, so the two good starts are opposite. Right: read from the starting point of the walk (position 6), the circle is the triple of paths NNEE with NENE and EENN below it"></p>

<p align="center"><b>Triples of lattice paths (α, β, γ) from (0,0) to (m,n) with β and γ weakly below α number (m+n+1)!(2m+2n+1)! / ((m+1)!(2m+1)!(n+1)!(2n+1)!); here is a bijective proof.</b><br><sub>Stanley, Bijective Proof Problems, Problem 235, marked [*]: "a combinatorial proof of the problem is not known".</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Kreweras and Niederhausen (1981) counted the triples $`(\alpha,\beta,\gamma)`$ of east/north lattice paths from $`(0,0)`$ to $`(m,n)`$ in which $`\beta`$ and $`\gamma`$ both stay weakly below $`\alpha`$:

```math
f(m,n)=\frac{(m+n+1)!\,(2m+2n+1)!}{(m+1)!\,(2m+1)!\,(n+1)!\,(2n+1)!}.
```

Their proof is algebraic ($`P`$-partitions and recurrences), and Wood, Blythe and Evans (2020) indicate a generating-function proof. Stanley asks for a bijective proof as Problem 235 of his *Bijective Proof Problems*. He marks it `[*]` ("a combinatorial proof of the problem is not known") and lists it among "the most interesting open bijections". For $`m=n=1`$ the five triples are $`(NE,NE,NE)`$, $`(NE,NE,EN)`$, $`(NE,EN,NE)`$, $`(NE,EN,EN)`$ and $`(EN,EN,EN)`$.

This note gives an explicit bijection, linear time in each direction. With $`L=m+n+1`$, a pair made of a binary word of length $`L`$ and one of length $`2L`$ is read as a walk around a circle on which the short word goes round twice. A cycle-lemma cut, the exchange of two bits and a second cut identify

```math
\mathcal W(L,n)\times\mathcal W(2L,2n+1)\;\longleftrightarrow\;\mathcal W(L,n+1)\times\mathcal W(2L,2n)\;\sqcup\;\{0,\dots,L-1\}\times\mathcal X(m,n),
```

where $`\mathcal W(s,k)`$ is the set of binary words of length $`s`$ with $`k`$ ones and $`\mathcal X(m,n)`$ is the set of triples. Each pair whose two strictly positive starting points are diametrically opposite, read from the start in the second half of the circle, is a triple of paths together with one of $`L`$ marked positions. Taking sizes gives $`L\,f(m,n)=\binom Ln\binom{2L}{2n+1}-\binom L{n+1}\binom{2L}{2n}`$, which is the product formula. We found no earlier bijective or other combinatorial proof, and no earlier statement of this difference identity; the equivalent single product $`\binom Ln\binom{2L-1}{2n}/((n+1)(2n+1))`$ is in OEIS A111910 (Greubel, 2021). The full text of Kreweras–Niederhausen (1981) was not available to us; Hopkins describes its proof as algebraic.

Preprint v1, 13 December 2026, not peer reviewed; folder version 2, 17 December 2026. Zenodo: version 2 [doi:10.5281/zenodo.25337926](https://doi.org/10.5281/zenodo.25337926), identical to this folder at the tag `three-paths-bijection-v2`; all versions [doi:10.5281/zenodo.25140838](https://doi.org/10.5281/zenodo.25140838) (v1: [doi:10.5281/zenodo.25140839](https://doi.org/10.5281/zenodo.25140839), tag `three-paths-bijection-v1`). Hexagon: [2612.03510](https://hexagonmath.org/2612.03510).

Version 2 adds a Lean formalisation of Theorem 1: the bijection, identity (2) and formula (1), for all m and n (`lean/`). The note is unchanged.

AI use: the construction and its proof were found by OpenAI's Codex from a brief prepared with Claude, after two earlier rounds that gave bijections with a marked growth rule and a count-driven matching. Claude Opus 5.5 (Anthropic) checked every step by hand, wrote the independent verification program and drafted the note. The Lean formalisation was written by Codex, with most proof modules drafted by Claude Sonnet (Anthropic); Claude Opus 5.5 rebuilt it and wrote its mutation suite. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `threepaths.tex` and `threepaths.pdf`.
- `verify/` (Python 3.11 or later, standard library only, and a C++17 compiler). Each check exits nonzero on failure; `independent.py`, `circles.py` and `run_all.py` refuse to run under `python3 -O`, and `verify.cpp` refuses to compile with `-DNDEBUG`.
  - `independent.py` (Claude, shares no code with the Codex programs): the forward map written from the text of the note. It implements the forward map only (no inverse). For every $`m+n\le6`$ it checks Lemma 2 (the cycle-lemma position is unique and is the step into the first minimum), Lemma 3 from each good start (exactly two good positions, the other one given by the last visit to height 1), Proposition 4 and Theorem 1 (the forward map is injective and its image is exactly the target, which makes it a bijection, with the triples enumerated by brute force from the definition), identities (1) and (2), and both worked examples.
  - `circles.py` (Codex): the readable maps `split` and `join`, each other's inverse on every object with $`m+n\le5`$, and the fibre counts.
  - `verify.cpp` (Codex): a bit-string implementation that tests both compositions and the codomain against an independently generated target. `full.txt` records its run for all $`m+n\le10`$ (931,964,002 objects on each side).
  - `run_all.py`: runs `independent.py 6`, `circles.py`, and `verify.cpp` for $`m+n\le8`$.
  - `mutants/claims.toml` with `mutate.py`: twelve false variants of the note's claims planted in `independent.py`. Every one is rejected.

- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: Theorem 1 in full (the explicit equivalence, identity (2) and formula (1) for every m, n), no hypotheses, standard axioms only; 5 false variants of the statements, all rejected. `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
c++ -std=c++17 -O3 verify.cpp -o /tmp/verify235 && /tmp/verify235 10    # optional, the full.txt run
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd ../paper && latexmk -pdf threepaths.tex
```

`run_all.py` takes about half a minute and the mutation suite about two minutes. The $`m+n\le10`$ run takes much longer.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
