# A two-sided K-theoretic transition formula for involution Grothendieck polynomials

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="For y = 2143 and its orbit {3,4}, the minus index set is the diamond 2143, 3412, 4231, 4321, where 4321 is reached by rank conditions and is not a Monk cover; the plus index set is 2143 and 21543; multiplying the weighted sum over the minus set by 1 + beta x3 (+) x4 gives the weighted sum over the plus set"></p>

<p align="center"><b>Marberg, Morales and Yu, and Hamaker and Weigandt, note that transition equations for involution Grothendieck polynomials had not been written down. This folder writes them down and proves them, for every involution and every orbit, with index sets cut out by rank conditions, and uses them to prove the bumpless pipe dream formula that Marberg, Morales and Yu conjectured (their Conjecture 3.8).</b><br><sub>Marberg–Morales–Yu, arXiv:2611.19371 (after Conjecture 3.8); Hamaker–Weigandt, arXiv:2611.34697, Remark 1.2.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For an involution $`y`$ in a symmetric group and an orbit $`y(j)=k`$, $`j\le k`$, the theorem states

$$(1+\beta\,x_{j\oplus k})\sum_{v\in K^-(y;j,k)}\beta^{\ell_{\rm inv}(v)-\ell_{\rm inv}(y)}\widehat G_v=\sum_{v\in K^+(y;j,k)}\beta^{\ell_{\rm inv}(v)-\ell_{\rm inv}(y)}\widehat G_v ,$$

where $`\widehat G_v`$ is the involution Grothendieck polynomial, $`x_{j\oplus k}=x_j+x_k+\beta x_jx_k`$ (or $`x_j`$ when $`j=k`$), and $`K^\pm(y;j,k)`$ is the set of involutions $`x\ge y`$ whose rank matrix agrees with that of $`y`$ outside the cells raised by the minus (respectively plus) covers of the involution Monk rule. A one-sided formula for $`\widehat G_z`$ follows (Corollary 11.1). Its sum can contain involutions longer than $`z`$, so it is not a recursion on length, but every involution in it has a smaller maximal Rothe element (Theorem 12.1), so it is a recursion on that.

Version 2 uses it to prove Marberg–Morales–Yu's Conjecture 3.8 (Theorem 13.15): for every involution $`z`$,

$$\widehat G_z=\sum_{D\in\mathrm{InvBPD}_K(z)}\beta^{|\mathrm{blank}(D)|-\ell_{\rm inv}(z)}\prod_{(i,j)\in\mathrm{blank}(D)}x_{j\oplus i}\prod_{(i,j)\in\mathrm{upturn}(D)}(1+\beta\,x_{j\oplus i}),$$

a sum over the K-theoretic bumpless involution pipe dreams of $`z`$. In terms of symmetric alternating sign matrices, adding $`P_{\eta(z)}-P_z`$ is a bijection under which each weight is the weight of the image times an explicit factor, and so realises Corollary 11.1; identifying its image reduces to a factorisation theorem for ordinary permutations (Theorem 13.9). The naive index sets (joins of covers, closures under minimal upper bounds, intersections of upper sets) are false, with explicit counterexamples in the paper.

Preprint v3, 18 December 2026 (v1: 7 December 2026, v2: 8 December 2026); not peer reviewed. Zenodo, all versions: [doi:10.5281/zenodo.24939477](https://doi.org/10.5281/zenodo.24939477); each version is identical to this folder at its tag (`involution-grothendieck-transition-v1`, `-v2`, `-v3`). Hexagon: [2612.03923](https://hexagonmath.org/2612.03923). New results: the K-theoretic transition formula for involution Grothendieck polynomials, named as missing by Marberg–Morales–Yu (arXiv:2611.19371) and Hamaker–Weigandt (arXiv:2611.34697), and (version 2) a proof of Marberg–Morales–Yu's Conjecture 3.8. Theorem 2.3, with its stability corollary, is formalised in Lean 4 (`lean/`), taking as hypotheses only published results that the paper cites; Sections 12 and 13 are not formalised. The proofs were checked step by step by two models, and the theorems and their main lemmas by two independent programs that share no code.

Version 2 adds Section 12 (the one-sided formula is a recursion on the maximal Rothe element, which also answers the v1 referee's termination question) and Section 13 (the bumpless pipe dream formula); Sections 1, 11 and 14 are revised to match, and Sections 2–10 are unchanged.

Version 3 adds the Lean formalisation of Theorem 2.3 (`lean/`, described in Section 14.2) and updates the AI declaration; the mathematics is unchanged.

AI use: Claude (Anthropic, Opus 5.5) led the work, found the statement and the rank-condition index sets by computation, and proved the lifting property, the one-generator lemma, the region profile and region identity, the ascent pairing in $`K(w)`$, and the (b1) face; it wrote `verify/claude-e2e/`. Codex (OpenAI) found the reduction to the transport lemma, the base family, a rank-matrix proof of the free-rise criterion (the criterion itself is Hamaker–Marberg–Pawlowski, Corollary 3.17) and locality, the path lemma, the witness and selector theorems, the face identity for one descending generator, the generator laws and the threshold-face theorem; it wrote `verify/codex-check/` in a fresh session that had only the proof and the source paper. Each model checked the other's steps line by line. In version 2, Codex proved the decrease theorem (12.1), the ASM side of the base lemma (Proposition 13.5, Lemma 13.6) and the two-star theorem (13.9); Claude found the bijection of Theorem 13.13 (Codex found the same map independently), proved the remaining lemmas of Section 13 except Lemma 13.3, which is Hamaker–Weigandt Lemma 4.1 restated, and the bijection's weight count, and assembled the proof; Codex then checked the assembled proof in a fresh session and wrote `verify/codex-bpd/`, and Claude wrote `verify/claude-bpd/`. In version 3, Codex wrote a Lean formalisation of Theorem 2.3 in which the ascent case of Lemma 3.1 and the single-arc identities behind Theorem 6.2 were hypotheses; Claude ported it to Lean 4.36, proved the first and derived the second from the cited value of $`\widehat G_{s_m}`$, and wrote the mutation suite and the vacuity check. The paper's declaration lists every result by number. The author is responsible for the content.

## Contents

- `paper/`: `main.tex` with the section files `s1-intro.tex` … `s14-end.tex`, and `main.pdf` (41 pages).
- `lean/`: the Lean 4 formalisation of Theorem 2.3 and Corollary 5.7 (Lean v4.36.0, Mathlib). `lean/README.md` maps the paper's statements to Lean names and lists the four cited hypotheses. `IG.theorem_2_3` uses only the standard axioms (`axiom-validation.txt`); `scripts/mutants.toml` plants 9 false statements, all rejected; `scripts/vacuity/` shows that the hypotheses hold for the actual $`\widehat G`$ when $`N\le 6`$.
- `verify/claude-e2e/` (Python 3.11+, sympy): `e2e.py`, an end-to-end check built only from the definitions in Sections 2–3 of the paper. It computes $`\widehat G`$ by the downward divided-difference recursion.
  - `python3 -I e2e.py poly N`: Theorem 2.3 as exact polynomial identities, every $`y\in I_{N-1}`$ inside $`I_N`$ and every orbit. Output for N = 7 in `poly7.txt` (306 cases).
  - `python3 -I e2e.py sets N`: the transport lemma as used in Section 11, Lemma 10.1 and Theorems 10.3, 10.4, 10.6, 10.8, as set statements for every $`v\in I_N`$. Output for N = 7, 8 in `sets7.txt`, `sets8.txt`.
  - It exits 1 on any failure. Its printed labels use the working-proof numbering; the docstring maps them to the paper.
  - `mutants_sets.toml`, `mutants_poly.toml`, `mutate.py`: 7 planted errors, one per named statement, all rejected (`mutation_results.md`).
- `verify/codex-check/` (Python 3): Codex's independent check. Shares no code with `claude-e2e`. It computes $`\widehat G`$ from staircase subwords and Demazure products. Each script exits 1 if any check fails.
  - `check.py`: intrinsic generators, free rises, one-generator sets, exact polynomial identities, the threshold-face theorem, every transport statement, the region identity and (b1).
    - `results.jsonl` is the run `--max 9 --poly 8`, ambient N ≤ 9, with exact polynomials for n ≤ 7.
    - `results_N9_poly.jsonl` is `check(9, True)`: 3,984 exact polynomial cases at n = 8, 116,256 transport cases, 94,320 threshold-face cases, and 8,624 cases each for the region identity and (b1). 0 failures; 181 s.
  - `extra.py` (`extra_results.jsonl`): the path rule to $`I_{10}`$, the one-descending-generator face, padding stability, and the compressed cores met in Theorem 8.8.
  - `elementary.py` (`elementary_results.jsonl`): the lifting property, the restriction length formula, the terminal matching bound, and the full core table of Theorem 8.8 recomputed from scratch.
- `verify/claude-bpd/` (Python 3.11+, numpy, sympy; uses the rank helpers of `claude-e2e/e2e.py`): `bpd.py` checks Sections 12–13, with keys computed by Weigandt's inflation. It exits 1 on any failure.
  - `python3 -I bpd.py decrease N` (Theorem 12.1), `base N` (Proposition 13.10), `twostar n` (Theorem 13.9 on raw rank fibres, with the explicit inverse), `bij N` (Theorem 13.13 with its weights and bijectivity), `poly N` (Theorem 13.15 as exact polynomial identities, $`\widehat G`$ by divided differences).
  - Outputs of the full runs `decrease 8`, `base 8`, `twostar 7`, `bij 8`, `poly 7` (all failures 0; `poly 7` about 2 minutes) are in `results.txt`.
  - `mutants_bpd.toml`: 9 planted errors, one per statement, all rejected by `bpd.py all 5` (run with `../claude-e2e/mutate.py`; `mutation_results.md`).
- `verify/codex-bpd/` (Python 3, standard library): Codex's independent check of Sections 12–13, written in a fresh session; shares no code with `claude-bpd` or `claude-e2e`. Keys by pipe labels. `README.md` maps its labels to the paper; `audit-report.txt` has its audit, commands and complete output (two-star on all of $`S_7`$, the base lemma for $`z\in I_8`$ against $`I_9`$, Theorem 13.15 for all 232 involutions in $`I_7`$).

## Reproduce

```
cd verify/claude-e2e
python3 -I e2e.py poly 6 && python3 -I e2e.py sets 7
python3 -I mutate.py mutants_sets.toml && python3 -I mutate.py mutants_poly.toml
cd ../codex-check
python3 check.py --max 8 --poly 7
python3 elementary.py
cd ../claude-bpd
python3 -I bpd.py decrease 6 && python3 -I bpd.py base 6 && python3 -I bpd.py twostar 6 && python3 -I bpd.py bij 6 && python3 -I bpd.py poly 6
python3 -I ../claude-e2e/mutate.py mutants_bpd.toml
cd ../codex-bpd
python3 check.py asm 2 3 4 5 6 7 && python3 check.py base 2 3 4 5 6 && python3 check.py star 2 3 4 5 6
python3 extra.py poly 1 2 3 4 5 6 && python3 lemmas.py 2 3 4 5 6 7
```

Lean (from `lean/`, after `lake exe cache get`):

```
lake build LeanProofs && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
```

The full runs are `e2e.py poly 7`, `e2e.py sets 8`, `check.py --max 9 --poly 8`, `python3 -c "import sys; from check import check, FAILED; check(9, True); sys.exit(1 if FAILED[0] else 0)"` (about 3 minutes) and `extra.py`; their outputs are the files listed above.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
