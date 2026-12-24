# Rational shears that do not generate free semigroups

<!-- visual:start -->
<p align="center"><b>The shears [[1, 3/q], [0, 1]] and [[1, 0], [3/q, 1]] satisfy a relation for every q &gt; 3 prime to 3, and the same holds for every rational λ with 0 &lt; |λ| &lt; 1 and numerator at most 8.</b><br><sub>Brenner and Charnow's 1978 question on numerator 3 answered · Guyot's question still open · Theorems A and D formalised in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean (part)</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`A=\begin{pmatrix}1&\lambda\\0&1\end{pmatrix}`$ and $`B=\begin{pmatrix}1&0\\\lambda&1\end{pmatrix}`$. For $`|\lambda|\ge1`$ different words in A and B always have different products. Guyot asked whether this can also happen for a rational λ with 0 < |λ| < 1 (Cassaigne and Nicolas, RAIRO ITA 46 (2012), Open question 9). Brenner and Charnow (Pacific J. Math. 77 (1978), p. 66) could not settle λ = 3/n. At λ = 4/5, for example, AB³A⁵⁰B = BA⁵⁰B³A.

- **Theorem A.** For every integer q > 3 prime to 3, the semigroup generated at λ = 3/q is not free.
- **Theorem B.** If the numerator of λ in lowest terms is at most 8, the semigroup is not free; for numerators 9 to 12 the same holds for denominators up to 10⁶.
- **Theorem C.** Relations A^x B^y A^z B^w = B^w A^z B^y A^x exist for all denominators up to X outside a set of size X exp(−c (log X)^α log log X).
- **Theorem D.** At λ = (q − 1)/q with q ≥ 7 prime, no two distinct positive words with at most four runs are equal, so short relations cannot answer Guyot's question.

The relations come from one equation in four positive integers (Brenner and Charnow's (5.1)) and from a recurrence that builds a word two runs at a time while keeping its matrix integral. For numerator 3, residues of q² modulo 9, 7 and 16 decide which path of the recurrence closes.

Preprint v1, 22 December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25526784](https://doi.org/10.5281/zenodo.25526784), identical to this folder at tag `rational-shears-v1`. Hexagon: [2612.06185](https://hexagonmath.org/2612.06185). The author used AI tools in this work. Codex (OpenAI, model gpt-6.3-astra) first obtained the constructions and proofs of the divisor test, the numerator-3 recurrence, the certificates of Theorem B, Theorem C and Theorem D, and refereed the draft. Claude (Anthropic, Opus 5.5) wrote the symmetric-relation criterion in continuant form, checked every proof line by line, wrote the independent verifiers and the Lean files, and drafted the paper. The author is responsible for its content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Section 2 criteria, Lemma 1, Lemma 3, Proposition 4, Corollary 5 | Lean 4 |
| Theorem A (Section 4, every q) | Lean 4; also `verify/verify_3q.py` for q ≤ 3000 |
| Theorem B (Section 5 certificates) | two programs with no shared code; 18 planted errors all rejected |
| Theorem C (Section 6) | proved in the paper; not formalised |
| Theorem D (Section 7) | Lean 4 |

## Contents

- `paper/`: `rational-shears.tex` and `rational-shears.pdf`.
- `verify/`: standard-library Python 3.11+. `README.md` there lists each command, what it checks and how long it takes.
  - `verify_3q.py`: rebuilds every numerator-3 relation from the table of Section 4 and multiplies it out exactly.
  - `verify_p3_8.py`, `verify_p9_12.py`: the independent checks of the Section 5 certificates.
  - `data/`: the certificates (explicit relations and polynomial families), with the certificate author's own audits `audit.py`.
  - `mutants/`: six suites of planted errors run by `mutate.py`; summary in `mutants/mutation-run.txt`, logs in `mutants/logs/`.
- `lean/`: Lean 4.36.0 and Mathlib v4.36.0. `lean/README.md` maps the paper's results to Lean names; `CheckClaims.lean` prints their axioms.

## Reproduce

```
cd paper && latexmk -pdf rational-shears.tex
cd ../verify
python3 -I verify_3q.py                       # under a second
python3 -I verify_p3_8.py data/p3-8           # about 10 seconds
python3 -I verify_p9_12.py data/p9-12         # about 25 seconds
sh mutants/prepare.sh && for s in table3q finite38 families38 finite912 extra912 families912; do python3 -I mutate.py mutants/$s.toml || exit 1; done   # optional, minutes
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
