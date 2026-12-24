# Does the smallest enclosing copy fit? Random points in a convex polygon

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/c7403d6bbbc7106e1780d8c34833854afcb0116f/assets/enclosing.svg" width="760" alt="Does the smallest copy fit?"></p>

<p align="center"><b>For many random points in an equilateral triangle, the smallest enclosing copy fits inside with probability tending to 13/48, not 1/2.</b><br><sub>Open problem settled · formally verified in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Drop $`n`$ random points into a disk and draw the smallest circle containing them: does it lie inside the disk? An answer on Mathematics Stack Exchange shows that the limiting probability is 1/2 ([question 4799757](https://math.stackexchange.com/q/4799757)). A follow-up on MathOverflow asked whether the same holds for a regular polygon and a smallest enclosing regular polygon, which may be rotated ([question 458571](https://mathoverflow.net/q/458571)).

The answer is no. For $`n`$ uniform points in a convex polygon $`K`$, the probability that some smallest similar copy of $`K`$ containing them lies inside $`K`$ converges to an explicit constant $`p(K)`$, given by a formula over a Poisson limit model (Theorems 1 and 10). For triangles the formula is explicit (Corollary 2): `p = 13/48` for the equilateral triangle, `7/24` for the right isosceles triangle, `29/96` for the 30-60-90 triangle. For the regular $`q`$-gon (Corollary 3),

`p_q = q tan(π/q) E[Vol(T) 1{0 ∈ int T}] + 1{q even} 8/(3q²)`,

where $`T`$ is the tetrahedron spanned by four independent points, each on a uniformly chosen vertical edge of the prism $`P_{q} \times [-1, 1]`$ at a uniform height; `p_4 = 1/4`, and numerically $`p_{q}`$ settles near 0.146, far from the disk's 1/2. The reason is the freedom to rotate the enclosing copy, which the disk does not have.

Preprint v4, 20 November 2026 (v1: 8 October 2026; v3: 24 October 2026), not peer reviewed. Zenodo: [doi:10.5281/zenodo.24406642](https://doi.org/10.5281/zenodo.24406642), identical to this folder at tag `smallest-enclosing-copy-v4`. Hexagon: [2612.02586](https://hexagonmath.org/2612.02586). Every theorem and corollary is formally verified in Lean 4 (`lean/`, standard axioms only), and so are the parts of the lemmas listed in Section 7 of the paper. The author used AI tools (Claude, Anthropic; Codex, OpenAI) in this work, as described in the paper's acknowledgement, and is responsible for its content.

**Version 2** (23 October 2026, tag `smallest-enclosing-copy-v2`): expository revision of the paper (Figures 1 and 2 referenced where their ideas are introduced). The results, programs and Lean files are unchanged from v1.


**Version 3** (24 October 2026, tag `smallest-enclosing-copy-v3`): after an AI review by Codex, cites the author's MathOverflow answer of 2 October 2026; states Lemma 7(a) for the cutoff model only on the witness event, where it is used; the witness bound holds for $`n \ge N(K, y)`$; marks the large-$`q`$ statements as numerical evidence; describes the simulations as approximations; states the Lean coverage of the lemmas exactly; and the verification scripts exit nonzero on failure. The theorem and corollary statements are unchanged; qualifications inside the proof of Theorem 1 were corrected. The mutation runs behind "every planted mutant is rejected" used the v1 harness, which counted any nonzero exit as a rejection; the stricter harness is shipped but has not been rerun.

**Version 4** (20 November 2026, tag `smallest-enclosing-copy-v4`): deposited on Zenodo, with the DOI recorded in the paper; the acknowledgement names Codex as AI reviewer of versions 3 and 4. After the v4 AI review: credits Kabluchko, Marynych and Molchanov (Israel J. Math. 2025) for the limit of the feasible region, which their Theorem 4.1 gives in general; corrects the 2×1 rectangle's formula entry in Table 2 from 0.2039 to 0.2031 (13/64) and states the accuracy of the numerical formula entries; describes the mutation-test coverage exactly; and `CheckClaims.lean` now prints the axioms of every name `Main.lean` checks. The theorems, proofs and Lean proof files are unchanged from v3.

## Contents

- `paper/`: `enclosing.tex`, `enclosing.pdf` and the figure source `fig_example.tex`.
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0, about 20,500 lines. `EnclosingCopy/Poisson` builds finite Poisson point processes, the multivariate Mecke equation and the comparison of iid samples with Poisson processes on shrinking windows (Mathlib has no point processes); `EnclosingCopy/Enclosing` formalises the paper. `lean/README.md` maps each result of the paper to its Lean name, `Enclosing/Main.lean` checks the statements of 136 names and prints the axioms of 99, and `CheckClaims.lean` states and prints the axioms of every name in either list, 152 in all (output in `axiom-validation.txt`, from an isolated build logged in `build-validation.log`). `SOURCE-SNAPSHOT.json` records the development commit and the hash of every file. `lean/scripts/` holds the mutation tests for selected statements: each plants a wrong constant, hypothesis or inequality in one file and checks that it is rejected with an error in that file (timeouts and crashes are inconclusive); the recorded v1 runs used an older harness that counted any nonzero exit as a rejection.
- `verify/`: the programs behind the numerical statements of Section 8.
  - Limit model by Monte Carlo: `general_K.py` (any polygon), `limit_fast.py` (triangle and square).
  - Formulas evaluated: `triangle_exact.py`, `triangle_closed.py` (Corollary 2, and the scan of 28,800 triangle shapes), `formula_K.py`, `formula_par.py` (Theorem 10 for polygons without and with parallel sides), `general_p.py`, `prism.py` (odd $`q`$) and `even_p.py` (Corollary 3).
  - Finite problem, exact LPs with a numerical (uncertified) search over rotations: `direct.py` (Table 3; its outputs are in `results/direct_results.txt`), `finite_K.py`, `sim.py`.
  - `recheck/triangle_values.py`: the triangle values of Corollary 2 from the closed form found in the formalisation, sharing no code with the programs above.

The numerical values (Tables 1 to 3, the triangle-shape scan, $`p_{q}`$ for $`q \ge 5`$) and Conjecture 4 are not formally verified.

## Reproduce

```
cd verify
python3 recheck/triangle_values.py                 # Corollary 2 values, seconds
python3 triangle_closed.py                         # Corollary 2 against triangle_exact.py, then the shape scan
python3 even_p.py 6 20000000 1                     # p_6, Table 1 (even q)
python3 general_p.py 5 20000000 1                  # p_5, Table 1 (odd q); prism.py 5 ... is the second implementation
python3 formula_par.py hexagon 2000000 1           # Table 2, formula column
python3 general_K.py hex_cs_irreg 20000 1          # Table 2, limit-LP column
python3 direct.py 3 1000 100000 1                  # Table 3, one row
cd ../paper && latexmk -pdf enclosing.tex
cd ../lean && lake exe cache get && lake build     # builds every module and prints the axiom audit
```

The scripts take NumPy and SciPy. Set `TIME_LIMIT=<seconds>` to cap a long run: the simulation scripts (`direct.py`, `general_K.py`, `limit_fast.py`, `sim.py`, `finite_K.py`, `general_p.py`) then print the estimate from the trials completed; the others stop. The Lean build takes about an hour on a laptop after the Mathlib cache is fetched.

## Licence

The paper and figure are released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
