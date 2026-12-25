# A generating tree for the arrow pattern (32; 1→3)

<!-- visual:start -->
<p align="center"><b>Permutations avoiding the arrow pattern (32; 1→3) are counted by F = 1 + t − t³, where t = x(1 + t − t³)/(1 − t): a second proof, by a generating tree whose labels behave like a stack.</b><br><sub>Zhou and Yu, arXiv:2609.29392, Section 7 · 1, 1, 2, 5, 15, 51, 190, 757, 3171, 13798, … · growth rate 1/ρ = 5.48443…</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Arrow patterns, introduced by Berman and Tenner, constrain the one-line notation of a permutation π and its cycle
structure π̂ = θ⁻¹(π) (Foata's first fundamental transformation) at the same time. A permutation contains
(32; 1→3) if some value x₁ is sent by π̂ to a larger value x₃ and some value strictly between them stands to the
right of x₃. Zhou and Yu (arXiv:2609.29392, Section 7) asked for the number of avoiders, "the only unresolved case
for |ν| ≤ 2", and whether (12; 3→3) and (23; 1→1) are arrow-Wilf-equivalent.

**Both questions were first answered by the Omega Institute**, with Lean proofs, in
[pull request #11203](https://github.com/the-omega-institute/trureturing/pull/11203) (the enumeration, merged
29 September 2026, by a last-cycle decomposition) and
[pull request #9968](https://github.com/the-omega-institute/trureturing/pull/9968) (the equivalence, merged
25 September 2026). This note gives a different proof of the enumeration, found independently before we knew of
theirs, and a refinement of the equivalence. Omega's equation F = 1 + xF + (xF)²C(xF), with C the Catalan series,
gives the same parametrisation through t = xF·C(xF), so the explicit coefficients and asymptotics follow from
either proof; what is new here is the route.

- **Theorem 1.1** (first proved in #11203 as the cubic). With t = x(1 + t − t³)/(1 − t), the generating function
  of the avoiders is F = 1 + t − t³; it satisfies x³F³ + (1 − x)(1 − 2x)F² − (2 − 3x)F + 1 = 0, its coefficients
  are an explicit double sum (Lagrange inversion), and a_n ~ c ρ⁻ⁿ n^(−3/2) with 1/ρ = 5.48443…, where ρ is a
  root of 23x⁴ + 30x³ − 31x² + 10x − 1.
- **The method.** Deleting the entry 1 from an avoider leaves an avoider, so the avoiders form a generating tree.
  Label each node by its right-to-left minima, writing C for a cut point (also a left-to-right maximum) and N
  otherwise. The children of a node are a push of C or a rewrite at one depth, so labels behave like a stack, and
  splitting walks at the moves that touch the bottom letter gives the whole count in two lines.
- **Theorem 1.2** (the equivalence was first proved in #9968). The number of avoiders of (12; 3→3) whose largest
  fixed point of π̂ is m equals the number of avoiders of (23; 1→1) whose smallest fixed point is n + 1 − m, and
  both equal Rakotondrajao's number d^(m−1)_(n−1) (Integers 7, 2007, #A36), Euler's difference table with column
  k divided by k!; the alternating sum is in OEIS A086764.

Preprint v1, 25 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25627530](https://doi.org/10.5281/zenodo.25627530), identical to this folder at tag `arrow-32-1to3-v1`. Prepared with AI assistance: Claude (Anthropic) found the proofs, ran the checks and drafted the text; Codex (OpenAI) checked both proofs independently and supplied the generating-function derivations of Section 5.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1.1 in the form of the cubic (1), through the insertion argument (Lemmas 3.1–3.3, with Lemma 2.1 built into it) and the walk count (Lemma 4.1) | Lean (`lean/`), on the literal definition; axioms standard; 7 mutants rejected |
| Theorem 1.2 as the refined identity A(n, m) = B(n, n + 1 − m) and the equivalence, with Zhou–Yu's Theorems 3.1 and 5.5 proved on the way | Lean (`lean/`); axioms standard; 8 mutants rejected |
| The parametrisation, formula (2), the asymptotics and the bivariate generating function | symbolic and numerical checks (`verify/verify_paper.py`), not Lean |
| Every number in the paper: counts by brute force (n ≤ 9), tree (n ≤ 14), double sum (n ≤ 20), the parametrisation, the system of Lemma 4.1, the quartic, ρ, c, the ratio at n = 4000, Example 3.4, Figure 1, Remark 4.3, Theorem 1.2 for n ≤ 9 and j, N ≤ 30, Remark 5.1; Lemmas 3.2–3.3 gap by gap for every avoider with n ≤ 7 | `verify/verify_paper.py` (no mutation suite) |
| Theorem 1.1 again, by a memoised scan of Lemma 2.1 (n ≤ 14), the label tree (n ≤ 14) and the series (n ≤ 20); written separately from `verify_paper.py`, though both implement the same definition and the same label rule | `verify/check_all.py` |
| Theorem 1.2 again (brute force n ≤ 7, generating function j, N < 9) | `verify/check_companion.py` |
| Planted errors in the two rechecks | 12 + 7 mutants, all rejected with an assertion failure (`verify/mutants/`) |

## Contents

- `paper/`: `arrow-32-1to3.tex` and `arrow-32-1to3.pdf`.
- `verify/`: the three scripts above (Python 3 with SymPy; each refuses to run under `python -O`), `mutate.py` and `mutants/` (the suites and their last runs).
- `lean/`: the Lean 4 formalisation; see `lean/README.md`.

## Reproduce

```
cd paper && latexmk -pdf arrow-32-1to3.tex
cd ../verify && python3 -I verify_paper.py                 # ALL PAPER CLAIMS VERIFIED, about 40 seconds
python3 -I check_all.py && python3 -I check_companion.py . # ALL CHECKS PASS, COMPANION CHECKS PASS
python3 -I mutate.py mutants/check_all.toml                # optional, 12/12 rejected
python3 -I mutate.py mutants/check_companion.toml          # optional, 7/7 rejected
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
