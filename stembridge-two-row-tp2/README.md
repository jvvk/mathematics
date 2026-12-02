# Two-row monomial immanants on TP₂ matrices: all cases with n ≤ 8, rank two, and the rank-one layer

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A permutation of cycle type (5,2) is multiplied by a transposition joining its two cycles, giving a 7-cycle; the change in weight is a 2 by 2 minor of the matrix, nonnegative on TP2 matrices when the two coloured arrows do not cross; beside it, the three results: every two-row shape with n at most 8, rank at most two, and the degree-b layer"></p>

<p align="center"><b>Stembridge asked in 1992 whether nonnegative 2 × 2 minors are enough to make a two-row monomial immanant nonnegative. Yes for every two-row shape with at most eight boxes, by exact certificates accepted by two independent checkers; yes for every matrix of rank at most two; and the lowest nonzero layer of a natural parametrisation is always nonnegative.</b><br><sub>Stembridge, Some conjectures for immanants, Canad. J. Math. 44 (1992), Question 2.9.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For a two-row shape $`\lambda=(a,b)`$, the monomial immanant is $`\phi^{(a,b)}[A] = ab\,S_{a,b}(A) - n\,C_n(A)`$, where $`S_{a,b}`$ sums the weights $`\prod_i a_{i\sigma(i)}`$ of permutations of cycle type $`(a,b)`$ and $`C_n`$ those of $`n`$-cycles. Stembridge's Question 2.9 asks whether $`\phi^\lambda[A] \ge 0`$ whenever every minor of A of order at most ℓ(λ) is nonnegative. For totally nonnegative A the two-row case has been known since Wolfgang (1997); the question is whether the 2 × 2 minors alone suffice.

- **n ≤ 8.** For every two-row shape with at most eight boxes, $`\phi^\lambda[A]\ge 0`$ on TP₂. New cases: (4,2), (5,2), (4,3), (6,2), (5,3). Every positive TP₂ matrix is written in a multiplicative parametrisation; after a forced common factor, every coefficient of the resulting polynomial is certified nonnegative by a finite proof tree of binomial splits and explicit cancellation flows.
- **Rank two.** $`\phi^{(a,b)}[A]\ge 0`$ for every TP₂ matrix of rank at most two, for all $`a>b`$, through the 2 × 2 identity $`p_ap_b - p_{a+b} = \det(T)^b\,p_{a-b}(T)`$.
- **The rank-one layer.** In the parametrisation, every coefficient of degree below b vanishes and the degree-b part is nonnegative, for all n.

Preprint v1, 2 December 2026; not peer reviewed; new partial result (Stembridge's Question 2.9 for two-row shapes: settled for n ≤ 8 and for rank at most two; open in general). Zenodo: [doi:10.5281/zenodo.24756558](https://doi.org/10.5281/zenodo.24756558), which holds this folder at the tag `stembridge-two-row-tp2-v1` together with the two n = 8 certificates. There is no Lean formalisation; the n ≤ 8 result is a certified computation.

AI use: Codex (OpenAI) found the rank-two argument, the parametrisation and certificate method, the Schur-complement obstruction and Conjecture 7.2, and wrote the original checker `verify/finite_proof.py`. Claude Fable (Anthropic) found the proof of the layer formula and the path-pair lemma. Claude (Anthropic) led the work, wrote the C search `gen.c`, the C checker `verify.c`, the streaming checker `verify_stream.py` and the mutation harness, and checked every proof line by line. The author is responsible for the content.

## Contents

- `paper/`: `main.tex`, `main.pdf`.
- `verify/` (a C compiler and Python 3.10 or later; run every command from `verify/`):
  - `gen.c`: the certificate search. Not trusted: its output counts only after both checkers accept it.
  - `verify.c`: checker 1, written separately from `gen.c`; shares no code with it.
  - `verify_stream.py` with `finite_proof.py`: checker 2, built on the original root polynomial and binomial split; explicit checks, refuses `python -O`. Shares no code with `gen.c` or `verify.c`.
  - `c32h1.txt`, `c42.txt`, `c43h1.txt`, `c52.txt`: certificates for (3,2), (4,2), (4,3), (5,2).
  - `CERT_SHA256.txt`: hashes of the two n = 8 certificates `cert_62.txt` (3.0 GB, 5,564,754 nodes) and `cert_53.txt` (1.1 GB, 622,203 nodes), which are on Zenodo (zstd-compressed); `run8.sh` regenerates them in resumable units.
  - `mutate_certs.py` → `mutation_results.md`: controls accepted, nine kinds of corrupted certificate and a false root rejected by both checkers; timeouts and crashes count as failures.
  - `immanant.py` (exact φ^λ, the check of Lemma 2.1), `bruhat_flow.py` (the max-flow obstruction of Section 6).
  - `*.log`: run and verification logs; `pyverify2_62.log`, `pyverify2_53.log` are the n = 8 checks by the final Python checker.

## Reproduce

```
cd verify
cc -O2 -o gen gen.c && cc -O2 -o verify verify.c
for c in "3 2 c32h1.txt" "4 2 c42.txt" "4 3 c43h1.txt" "5 2 c52.txt"; do set -- $c; ./verify $1 $2 $3 && python3 -I verify_stream.py $1 $2 $3; done
python3 -I mutate_certs.py
```

For n = 8, download `cert_62.txt.zst` and `cert_53.txt.zst` from Zenodo, decompress with `zstd -d --long=27`, compare with `CERT_SHA256.txt`, then `./verify 6 2 cert_62.txt`, `./verify 5 3 cert_53.txt` and the same with `python3 -I verify_stream.py` (much slower than the C checker).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
