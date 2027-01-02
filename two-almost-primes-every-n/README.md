# Every integer is a sum of two integers whose product has at most four prime factors

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Scatter plot of the number of ways to write an odd N as p + 2m with p prime, m odd, squarefree, with at most two prime factors and not divisible by p, for odd N up to 100,000. The counts rise to about 4,500 in two bands; the only odd N with none are 3, 5, 7, 9 and 15."></p>

<p align="center"><b>Every N ≥ 2 is a + b with ab a product of at most four primes. For odd N this comes from writing N = p + 2m with p prime and m a product of at most two primes, proved for every odd N other than 3, 5, 7, 9 and 15, by computation up to 8·10¹² and above it using the generalised Riemann hypothesis for Dirichlet L-functions (OpenAI's unrefereed December 2026 proof); without it, for odd N ≥ e^18106 (an explicit form of Huixi Li's 2019 theorem). The bounds 4 (even) and 5 (odd) for every N were first proved in an AI-generated paper posted by Mike Lawler on 1 January 2027; before that the bound for every N was 32.</b><br><sub>Question raised by Mike Lawler (X, 1 January 2027), following the Euler 8n+3 paper.</sub></p>

<p align="center"><sub><a href="paper/sums.pdf">paper</a> · <a href="verify">programs</a> · <a href="lean">Lean</a> · <a href="https://doi.org/10.5281/zenodo.25897859">Zenodo</a> · <a href="https://hexagonmath.org/2701.01248">Hexagon</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Write Ω(n) for the number of prime factors of n counted with multiplicity. How small can Ω(ab) be made, for every
N ≥ 2, over the splits N = a + b with a, b ≥ 1? Rényi and Chen bounded it for large even N; explicit bounds valid for
every N were 40 (Dudek and Dunn), 33 (Campbell) and 32 (de Morais). On 1 January 2027 an AI-generated paper with
certificates in Mike Lawler's repository [MikeLawlerMath/Twin-Prime-Work](https://github.com/MikeLawlerMath/Twin-Prime-Work)
proved 4 for even N and 5 for odd N. For large odd N, Huixi Li (Ramanujan J. 49, 2019) proved that N is a prime plus twice
a product of at most two distinct odd primes, with no explicit threshold. The bound three for odd N is a binary problem of
Lemoine type, beyond the parity barrier of sieve methods.

- **Theorems 1-3 (unconditional).** Every N ≥ 2 is a + b with ab squarefree and Ω(ab) ≤ 4 (N even) or 5 (N odd), with
  at least N/(320 log² N) such splits, and with interval, progression and weighted versions. Found independently of
  Lawler's paper, which proves the bounds 4 and 5 without the squarefree, counting and size conditions.
- **Theorem 4 (unconditional).** Every odd N ≥ e^18106 is m + 2p with p prime, m squarefree with at most two prime
  factors and 2pm squarefree, by an explicit switched sieve: an explicit form of Li's theorem.
- **Theorem 5.** Every odd N with log(N/2) ≥ 29 has more than N/(330 log² N) representations N = p + 2m with p prime,
  Ω(m) ≤ 2 and 2pm squarefree. It uses the generalised Riemann hypothesis for Dirichlet L-functions, proved in an
  unrefereed preprint by OpenAI (openai/math, family 384, Corollary 1.2), and only through the location of the zeros.
- **Proposition 3 (computation).** The same shape for every odd 5 ≤ N ≤ 8·10¹² + 1 (with m = 1 for N = 5, 7, 9, 15).
- **Theorem 6.** Hence every N ≥ 2 is a + b with Ω(ab) ≤ 4. With Li and Shen's even result (same hypothesis), the bound is
  three for even N and four for odd N.

Propositions 1 and 2 are the finite searches behind Theorems 1 and 4 (p + 2q with p, q distinct odd primes for odd N up
to 10¹¹ + 1 and 4·10¹² + 1, apart from 3, 5, 7, 9, 15).

Preprint v2, 2 January 2027 (v1: 2 January 2027); not peer reviewed. Version 2 adds the references to Huixi Li's
theorem and to Lawler's paper, and corrects v1's statement that no proof accompanied his report; the statements,
proofs, certificates and Lean are unchanged. Archived at Zenodo, [doi:10.5281/zenodo.25897859](https://doi.org/10.5281/zenodo.25897859) (v2, tag `two-almost-primes-every-n-v2`; v1: [doi:10.5281/zenodo.25887050](https://doi.org/10.5281/zenodo.25887050)); Hexagon [2701.01248](https://hexagonmath.org/2701.01248). The author used AI tools in this work: OpenAI's Codex found the proofs,
including those of Sections 11 and 12, wrote the certificate programs and refereed a draft; Anthropic's Claude Fable
checked the proofs independently, re-derived the inequalities of Section 12, reimplemented its certificates and reran the
computations; Anthropic's Claude (Opus 5.5) reran the certificates, checked the constants and the citations, wrote the
Lean formalisation and drafted the text, as described in the paper's acknowledgement. The author is responsible for the
content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1-3 | proofs in Sections 2-10; certificates `prep.py`, `direct.c`, `prior.py`, `large.cpp`, `audit.py` in `verify/`, outputs compared with `verify/expected/`; reimplemented independently by Claude Fable |
| Theorem 4, Proposition 2 | proof in Section 11 (published explicit estimates, constants cited with their table entries), checked by Claude Fable; `verify/chen/` |
| Theorem 5 | proof in Section 12; middle and tail certificates `verify/odd/middle.cpp`, `tail.cpp` in integer arithmetic, with constants in `constants.py`, `extra.py`; reimplemented in floating point by Claude Fable with margins at least as large |
| Proposition 3 and the odd range of Theorem 6 | `verify/odd/uniform.cpp` (squarefree shape) and `finite.cpp` (Ω(ab) ≤ 4), odd N ≤ 8·10¹² + 1; rerun independently by Claude Fable with its own sieve |
| Theorem 1, the deduction from the certificates (full interval, existence) | Lean 4 with Mathlib, no `sorry`, axioms propext, Classical.choice, Quot.sound only (`lean/axiom-validation.txt`); the certified numbers are hypotheses, see `lean/README.md`. Sections 11 and 12 are not formalised |
| The Lean statements can fail | 18 planted false variants (Ω ≤ 3 or 4 for odd N, 375 blocks, shifted thresholds, ...), all rejected (`lean/mutation-logs/`) |

The proof programs assert their conclusions and refuse to run with assertions disabled.

## Contents

- `paper/`: `sums.tex` with `parts/`, and `sums.pdf`; `fig/make_visual.py` draws `visual.svg`.
- `verify/`: Theorems 1-3 and Proposition 1 (`run.sh`, stored outputs in `expected/`); `chen/` for Section 11; `odd/` for
  Section 12 and Proposition 3. `barrier.py` is the model computation of Section 13, not part of any proof; `start.py`
  and `search_barrier.py` are exploratory.
- `lean/`: the Lean source (`LeanProofs/AlmostPrimeSums.lean`, importing `EulerAlmostPrime.lean`), `CheckClaims.lean`,
  the build and axiom records, and the mutation suite.

## Reproduce

Python 3.9+ (numpy for the figure), clang and clang++ with signed 128-bit integers; Lean 4.36.0 (elan).

```
cd verify && sh run.sh uniform        # Theorems 1-3, about 4 minutes; sh run.sh adds Proposition 1
sh chen/run.sh                        # Section 11 certificates, seconds; "full" adds Proposition 2 (hours)
sh odd/run.sh                         # Section 12 certificates, minutes; "full" adds finite.cpp to 8*10^12 (hours)
sh odd/run_extra.sh                   # cross-checks; "full" adds uniform.cpp, Proposition 3 (hours)
cd ../lean
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean
```

Each driver compares the certificate outputs listed in the paper's appendix with the stored copies (`initial.txt` and
`deficit.out` in `verify/` are regenerated but not compared).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
