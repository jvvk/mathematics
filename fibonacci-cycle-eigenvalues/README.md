# Double eigenvalues of cycles weighted by the Fibonacci word

<!-- visual:start -->
<p align="center"><b>Weight the edges of an n-cycle 1 or 2 along the Fibonacci word. At n = 4F<sub>k</sub> (k ≥ 4) exactly F<sub>k</sub> eigenvalues of the Laplacian are double, and at the eigenvalue 1 the only other doubles are at n = 33, 53, 106.</b><br><sub>Conjecture settled (main part) · certified computation; partial transfer-matrix formalisation in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Give the edges $`\lbrace i, i+1\rbrace`$ of the $`n`$-cycle the weight $`a`$ or $`b`$ according as letter $`i`$ of the Fibonacci word $`\text{ABAABABAAB}\dots`$ is $`A`$ or $`B`$. Scott M. Foltz ([OEIS A401899](https://oeis.org/A401899), 15 November 2026, weights 1 and 2) conjectured that the Laplacian has $`3F_{k}`$ distinct eigenvalues when $`n = 4F_{k}`$, and that otherwise all $`n`$ are distinct except on a sparse set with one double eigenvalue.

- **Theorem 1.1.** For $`k \ge 4`$ and all positive weights $`a \ne b`$, the $`4F_{k}`$-cycle has exactly $`F_{k}`$ double eigenvalues, the spectrum of the $`F_{k}`$-cycle twisted by the phase $`i`$, and every other eigenvalue is simple. So $`a(4F_{k}) = 3F_{k}`$.
- **Theorem 1.2.** For weights 1 and 2, the number 1 is a double eigenvalue of the $`n`$-cycle exactly when $`n \in \lbrace 20, 33, 53, 106\rbrace`$. The proof is 2-adic.
- **Proposition 4.4.** For $`a, b > 0`$, $`a \ne b`$ and $`k \ge 4`$, the $`F_{k}`$- and $`2F_{k}`$-cycles have only simple eigenvalues.
- **Conjecture 6.1.** For weights 1 and 2 the only double eigenvalues off $`n = 4F_{k}`$ are those of Theorem 1.2. Exact search: none other for $`n \le 6000`$; none at all off $`n = 4F_{k}`$ for four other weight ratios, $`n \le 2000`$.

Preprint v2, 1 December 2026 (v1: 21 November 2026), not peer reviewed. Version 2 adds a Lean 4 formalisation, partial: Theorem 1.1, Proposition 4.4 and the bound $`n < 610`$ of Theorem 1.2 at the level of transfer matrices, without Lemmas 2.1 and 2.2 (which turn them into eigenvalue counts) or the finite computation; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.24718634](https://doi.org/10.5281/zenodo.24718634) (v1: [doi:10.5281/zenodo.24419102](https://doi.org/10.5281/zenodo.24419102)), identical to this folder at tag `fibonacci-cycle-eigenvalues-v2`. Hexagon: [2612.05637](https://hexagonmath.org/2612.05637). The proofs, programs, Lean formalisation and text were produced with Claude Opus 5.5 (Anthropic) under the author's direction, and OpenAI Codex reviewed the argument and the programs, as described in the paper's acknowledgements; the author is responsible for the content.

## Contents

- `paper/`: `fibonacci-cycle.tex`, `fibonacci-cycle.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with, partial. Over any ordered field, for $`k \ge 4`$ and weights $`a \ne b`$, both positive, it proves Lemmas 3.1, 4.1, 4.2 and 4.3, Lemma 3.2 from $`x_{2}`$ on (the trace map $`x_{j+3} = x_{j+2} x_{j+1} - x_{j}`$ for $`j \ge 0`$, with $`x_{0}`$, $`x_{1}`$, $`x_{2}`$ computed directly rather than through $`x_{-1}`$), and the transfer form of Theorem 1.1 ($`M^{(4F_{k})}(\lambda ) = I`$ if and only if $`tr M_{s_{k-1}}(\lambda ) = 0`$) and of Proposition 4.4 ($`M^{(F_{k})}(\lambda ) \ne I`$, $`M^{(2F_{k})}(\lambda ) \ne I`$); over $`Q`$ with weights 1 and 2 it proves Lemma 5.1, one step of Lemma 5.2, and that $`M^{(n)}(1) = I`$ forces $`n < 610`$. Not formalised: Lemma 2.1 (eigenspace of $`L_{n}`$ and fixed space of $`M^{(n)}(\lambda )`$) and Lemma 2.2 (simple roots), so the eigenvalue counts themselves; and the finite computation for $`1 \le n < 610`$, which is `lam1.py`. Standard axioms only, twelve false variants all rejected. `lean/README.md` maps the Lean names to the paper; its mutation runner needs Python 3.11 or later.
- `verify/` (Python 3 with numpy, sympy, python-flint; run from `verify/`). Every script except `spec.py` (helpers) asserts its results and exits nonzero on failure.
  - `certify.py K a b`: Theorem 1.1 exactly for $`k = 4..K`$: the gcd of the entries of $`M - I`$ over $`Q[\lambda ]`$ has degree $`F_{k}`$ and divides the squarefree $`tr M_{U}`$.
  - `scan.py N a b`: exact scan of all $`n \le N`$: the $`4F_{k}`$ counts, squarefree gcds, and, for the five tabulated ratios `b/a` only, the exceptional set ($`\lbrace 33, 53, 106\rbrace`$ for `b/a = 2`, empty for `7/15, 3, 5/2, 4`), asserted up to $`n \le 6000`$ (`b/a = 2`) and $`n \le 2000`$ (others); beyond those ranges, and for other ratios, results are reported, not asserted. `scan6000.txt` is the log of `scan.py 6000 1 2`.
  - `sym.py`: the Lemma 3.2 identities (symbolic).
  - `lemma_check.py`, `ostrowski_check.py`: Lemmas 3.1 and 5.2 (word identities).
  - `lam1_norm.py`, `lam1.py`: Lemma 5.1 (2-adic norms and trace valuations) and the finite part of Theorem 1.2.
  - `recheck.py`: independent of all the above: from the Laplacian matrices directly, deficits for $`n \le 700`$ (numerically, with a gap-separation test), doubles at $`n = 4F_{k}`$ against the twisted-cycle spectrum, and the finite part of Theorem 1.2 as the exact rank of $`L_{n} - I`$ over $`Q`$.
  - `mutants.py`: after checking that every unmodified program passes (including an unequal-weight baseline for the equal-weight mutant), eleven planted wrong variants (transfer matrix, equal weights, exceptional sets, invariant, weights, word factor, decomposition, twist phase); each must be rejected, a timeout or crash counting as a rejection.
  - `oeis-A401899-snapshot.json`: the OEIS record as fetched on 20 November 2026.

## Reproduce

```
pip install numpy sympy python-flint
cd verify
python3 certify.py 13 1 2 && python3 certify.py 11 3 7/5          # about 1 min
python3 scan.py 6000 1 2 && for w in "3 7/5" "1 3" "2 5" "1 4"; do python3 scan.py 2000 $w; done   # about 2 min; bash or sh ($w must split)
python3 sym.py && python3 lemma_check.py && python3 ostrowski_check.py && python3 lam1_norm.py && python3 lam1.py
python3 recheck.py                                                 # about 35 s
python3 mutants.py                                                 # about 1 min; must print 11/11 mutants killed
cd ../paper && latexmk -pdf fibonacci-cycle.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean   # a few minutes after the Mathlib cache
cd scripts && python3 mutate.py mutants.toml                                    # Lean mutants; must print 12/12 mutants rejected
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
