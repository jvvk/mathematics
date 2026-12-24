# Catalan numbers on the slit plane: combinatorial proofs (Stanley's Problems 236–237)

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A walk on the slit plane from the origin to (0,1), beside the three steps of the proof: barred loops equal signed pairs of Dyck paths, primitive loops by appending or removing a last piece, and the closing step giving the even-index Catalan convolution, which is 4^n Cₙ"></p>

<p align="center"><b>Square-lattice walks of length 2n+1 that avoid the half-line {(−k, 0) : k ≥ 0} and end at (0, 1) number 4ⁿCₙ; here are combinatorial proofs of this and the neighbouring slit-plane formulas.</b><br><sub>Stanley, Bijective Proof Problems, Problems 236–237, marked [?]: "uncertain whether a combinatorial proof is known".</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A walk on the slit plane starts at the origin and never returns to the half-line $`\lbrace (-k, 0) : k \ge 0\rbrace`$. Bousquet-Mélou and Schaeffer (2002), Bousquet-Mélou (2001) and Xin (2004) found, by solving functional equations, that many such walks are counted by Catalan numbers: for instance $`a_{0,1}(2n+1) = 4^{n}C_{n}`$ for square-lattice walks ending at $`(0, 1)`$. Stanley collects these formulas as Problems 236 and 237 of his *Bijective Proof Problems* and marks seven of them `[?]`. For $`n = 1`$ the four walks are `ENW`, `NEW`, `NWE`, `NNS`.

This note gives combinatorial proofs of 236(a), (b), (c), (d), (e) and 237(d), (e), and of the identity $`b_{1,1}(2n+1) + b_{-1,1}(2n+1) = 2\cdot 4^{n}C_{n}`$, which gives 237(b) together with any combinatorial proof of 237(a) (Stanley lists 237(a) without the `[?]` mark; we have not located its proof). The walks are cut at their visits to the horizontal axis and the pieces sorted into cycles (the Spitzer–Bohnenblust cycle lemma); barred loops are then identified with signed pairs of Dyck paths by sign-reversing involutions, and a closing step turns the endpoint $`(0, 1)`$ into Shapiro's convolution $`\sum C_{2k}C_{2n-2k} = 4^{n}C_{n}`$, which has a bijective proof by Hajnal and Nagy. The formulas are known, and so are several steps: the proof of 236(b) is Bousquet-Mélou's cycle-lemma argument, Nadeau (FPSAC 2006) gave a bijection for the smallest positive-axis endpoint, and the odd-cycle recolouring adapts Spivey's involution (total semilength in place of cycle length). What is new is the identification of barred loops with signed pairs of Dyck paths, which gives 236(a), (c), (e), and the cycle-sorting proofs of 236(d), of 237(e), of 237(d) with $`i \ge 2`$ and of the identity behind 237(b); 237(d) with $`i = 1`$ was already covered. The proofs are finite counting arguments, not direct bijections, and they are a combinatorial form of Bousquet-Mélou's factorisation with logarithms of generating functions. A direct bijection for 236(a) remains open.

Preprint v2, 28 November 2026 (v1: 27 November 2026), not peer reviewed. Zenodo: version 2 [doi:10.5281/zenodo.24638293](https://doi.org/10.5281/zenodo.24638293), identical to this folder at the tag `slit-plane-catalan-v2`; all versions [doi:10.5281/zenodo.24572972](https://doi.org/10.5281/zenodo.24572972) (v1: [doi:10.5281/zenodo.24572973](https://doi.org/10.5281/zenodo.24572973), tag `slit-plane-catalan-v1`). Hexagon: [2612.02835](https://hexagonmath.org/2612.02835).

Version 2: the whole note is now formalised in Lean, including Shapiro's identity, with no result taken as a hypothesis; clarity fixes throughout (Lemma 4 in two parts, the labelled-orbit count, the recolouring involution's domain, 236(c), (d) and 237(b), (d) spelled out). The mathematics is unchanged.

AI use: the argument was found by OpenAI's Codex (GPT-6.1) from a brief prepared with Claude, after earlier unsuccessful attempts recorded with Claude. Claude Opus 5.5 (Anthropic) checked every step by hand, wrote the independent verification program and the Lean formalisation, and drafted the note. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `slit.tex` and `slit.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure and refuses to run under `python3 -O`.
  - `independent.py` (Claude): transfer-matrix counts of square and diagonal slit walks; asserts the numerical statements of the theorem, Corollary 7, Proposition 8, Lemma 9 and the closing steps for $`n \le 7`$, recomputes the cyclic weights $`c_s(m, i)`$ from atom words for $`m \le 10`$, and rebuilds the loop counts from them through Lemma 4.
  - `codex_check.py` (Codex, shares no code with `independent.py`): the endpoint formulas of 236 and of 237(b), (d), (e) for $`n \le 8`$ (237(c) is listed in the note but not proved there, and the diagonal sum is checked by `independent.py` for $`n \le 7`$), every square step word up to length 8, the cycle-sorting bijections and their inverses on all increment lists with entries in {−2, …, 2} of length at most 5 with all labellings, the involution of Lemma 9 up to size 8, the marking argument of Lemma 6 up to length 7; six planted mutations. The odd-cycle involution of Proposition 8 is checked through its numerical consequence only, not run as a map.
  - `tree_bijection.py` (Codex): an explicit tree bijection for Shapiro's identity, checked with its inverse for $`n \le 5`$.
  - `run_all.py`: runs all three.
  - `mutants/claims.toml` with `mutate.py`: eleven false variants of the note's claims; every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: the whole note, standard axioms only, with five mutation suites (85 false variants of the stated results, all rejected). `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && for t in mutants mutants2 mutants3 mutants4 mutants5; do python3 mutate.py $t.toml; done
cd ../../paper && latexmk -pdf slit.tex
```

`run_all.py` takes a few seconds; the Python mutation suite under a minute; the Lean mutation suites about twelve minutes in all.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
