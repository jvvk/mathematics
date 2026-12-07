# A two-sided K-theoretic transition formula for involution Grothendieck polynomials

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="For y = 2143 and its orbit {3,4}, the minus index set is the diamond 2143, 3412, 4231, 4321, where 4321 is reached by rank conditions and is not a Monk cover; the plus index set is 2143 and 21543; multiplying the weighted sum over the minus set by 1 + beta x3 (+) x4 gives the weighted sum over the plus set"></p>

<p align="center"><b>Marberg, Morales and Yu, and Hamaker and Weigandt, note that transition equations for involution Grothendieck polynomials had not been written down. This folder writes them down and proves them, for every involution and every orbit, with index sets cut out by rank conditions.</b><br><sub>Marberg–Morales–Yu, arXiv:2611.19371 (after Conjecture 3.8); Hamaker–Weigandt, arXiv:2611.34697, Remark 1.2.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For an involution $`y`$ in a symmetric group and an orbit $`y(j)=k`$, $`j\le k`$, the theorem states

$$(1+\beta\,x_{j\oplus k})\sum_{v\in K^-(y;j,k)}\beta^{\ell_{\rm inv}(v)-\ell_{\rm inv}(y)}\widehat G_v=\sum_{v\in K^+(y;j,k)}\beta^{\ell_{\rm inv}(v)-\ell_{\rm inv}(y)}\widehat G_v ,$$

where $`\widehat G_v`$ is the involution Grothendieck polynomial, $`x_{j\oplus k}=x_j+x_k+\beta x_jx_k`$ (or $`x_j`$ when $`j=k`$), and $`K^\pm(y;j,k)`$ is the set of involutions $`x\ge y`$ whose rank matrix agrees with that of $`y`$ outside the cells raised by the minus (respectively plus) covers of the involution Monk rule. A one-sided formula for $`\widehat G_z`$ follows (Corollary 11.1); its sum can contain involutions longer than $`z`$, so it is an identity, not a recursion on length. The naive index sets (joins of covers, closures under minimal upper bounds, intersections of upper sets) are false, with explicit counterexamples in the paper.

Preprint v1, 7 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.24939478](https://doi.org/10.5281/zenodo.24939478), identical to this folder at the tag `involution-grothendieck-transition-v1`. New result: the K-theoretic transition formula for involution Grothendieck polynomials, named as missing by Marberg–Morales–Yu (arXiv:2611.19371) and Hamaker–Weigandt (arXiv:2611.34697). Their bumpless pipe dream conjecture (MMY Conjecture 3.8) is not proved here. There is no Lean formalisation. The proof was checked step by step by two models, and the theorem and its main lemmas by two independent programs that share no code.

AI use: Claude (Anthropic, Opus 5.5) led the work, found the statement and the rank-condition index sets by computation, and proved the lifting property, the one-generator lemma, the region profile and region identity, the ascent pairing in $`K(w)`$, and the (b1) face; it wrote `verify/claude-e2e/`. Codex (OpenAI) found the reduction to the transport lemma, the base family, a rank-matrix proof of the free-rise criterion (the criterion itself is Hamaker–Marberg–Pawlowski, Corollary 3.17) and locality, the path lemma, the witness and selector theorems, the face identity for one descending generator, the generator laws and the threshold-face theorem; it wrote `verify/codex-check/` in a fresh session that had only the proof and the source paper. Each model checked the other's steps line by line. The paper's declaration lists every result by number. The author is responsible for the content.

## Contents

- `paper/`: `main.tex` with the section files `s1-intro.tex` … `s12-end.tex`, and `main.pdf` (31 pages).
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

## Reproduce

```
cd verify/claude-e2e
python3 -I e2e.py poly 6 && python3 -I e2e.py sets 7
python3 -I mutate.py mutants_sets.toml && python3 -I mutate.py mutants_poly.toml
cd ../codex-check
python3 check.py --max 8 --poly 7
python3 elementary.py
```

The full runs are `e2e.py poly 7`, `e2e.py sets 8`, `check.py --max 9 --poly 8`, `python3 -c "from check import check; check(9, True)"` (about 3 minutes) and `extra.py`; their outputs are the files listed above.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
