# The Moscow cats problem for five to eight parts

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Five horizontal bands, one per part, with a mark at each exponent 0 to 779 showing which part that power of q belongs to; the pattern is a palindrome, and each part sums to 1.0680878285..."></p>

<p align="center"><b>The powers 1, q, …, q<sup>n</sup> of a real q in (0, 1) can be split into k groups with equal sums for k = 5, 6, 7 and 8; for k ≥ 9, q would need algebraic degree at least 15.</b><br><sub>A. Kushnir's problem from the Tournament of Towns and the Moscow Mathematical Olympiad 2025 (Kvant M2844), and MathOverflow 490414.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For which k are there a real q in (0, 1) and an integer n ≥ k such that {1, q, q², …, qⁿ} can be partitioned into
k parts with equal sums? The published solution of Kvant problem M2844 (2025, No. 8), by A. Yu. Kushnir and
V. I. Retinsky, gives k = 2, 3 and Retinsky's k = 4, and says that k ≥ 5 is open. A. Ustinov asked the question for
k ≥ 5 on MathOverflow (question 490414); the comments there already note that q must be an algebraic unit
(thematdev), that q → 1 as k grows (Ustinov) and that k = 5 has no solution with n < 38 (M. Alekseyev).

- **Theorem 1.** k = 5, 6, 7, 8 are possible, for example k = 5 with n = 779 and q = 0.81274948…, the root in (0, 1)
  of 1 − x³ − x⁵ − x⁷ + x¹⁰. The other cases use n = 5083, 17199 and 8187.
- **Theorem 2** (computer-assisted). If k ≥ 9 and a solution exists, then [Q(q) : Q] ≥ 15.
- **Theorem 3.** Along any sequence of solutions with k → ∞, n ≥ (1 − o(1)) k log k / log log k.
- **Theorem 4.** For each r only finitely many k are possible when the minimal polynomial of q has at most r nonzero
  coefficients (nonquantitative).

Each construction is a finite certificate: the minimal polynomial of q divides the difference of any two part
polynomials, which an integer recurrence checks. Theorem 2 enumerates every integer polynomial of degree at most 14
that could be the minimal polynomial of q, using an annulus that holds every conjugate and a positive-semidefinite
moment test, and excludes each of the 31,331 survivors by a Parseval inequality modulo k, linear weight
certificates and a few explicit root estimates. The question for k ≥ 9 is still open.

The four polynomials are not new: they are in Mossinghoff's tables of polynomials of small Mahler measure, and the one
used for five and six parts is Lehmer's polynomial, so there 1/q is Lehmer's number 1.17628…. The partitions are
what is new.

Preprint v1, 31 December 2026; not peer reviewed. The author used AI tools in this work: OpenAI's Codex
(gpt-6.3-astra) found the constructions, the necessary conditions, the enumeration and its exclusions and the proofs
of Theorems 3 and 4, and wrote the programs that produced the certificates; Anthropic's Claude (Opus 5.5) wrote the
independent checking programs, checked the proofs and drafted the text, as described in the paper's acknowledgement.
The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1 (the five certificates) | `verify/certificates/certificates.py` (Codex's integer recurrence, all five) and `verify/independent/claude_check_cats.py` (Claude: exact SymPy remainders, a 60-digit root, irreducibility, one root in (0, 1), and that each N is the least admissible length) |
| Theorem 2, enumeration (degree ≤ 14) | `verify/degree14/search.cpp` + `filter.py` (Codex) and `verify/independent/degree14/enum.c` + `filt.py` (Claude, written from the description; a numerical cross-check rather than a second certificate: floating-point Cholesky screening in `enum.c`, 50-digit mpmath roots in `filt.py`, and for degrees 11–14 a NumPy prefilter `filt2.py` that drops a polynomial only with a 10⁻⁴ margin); survivor lists identical, 31,331 polynomials (`compare_survivors.py`, exit 1 on any difference) |
| Theorem 2, nine-part energy test | `ene.cpp` / `quick.cpp` (Codex) and `independent/degree14/energy.c` (Claude): same three survivors, equal step counts (7,981,679,553 for d ≤ 13; 99,945,805,236 for d = 14) |
| Theorem 2, k ≥ 10 | weight certificates `w10.*`…`w21` checked by `verifyweights.py` (Arb); modular tests `fourier.py` (the Fourier shortcut, Lemma 11, 117 cases), `subenergy.cpp`, `crt.cpp`; the last case `top.py`. Claude's `energy_mod.c` and `energy_crt.c` re-exclude the 76 polynomials left for k = 10 and all 46 direct modular cases; the weight certificates and the Fourier shortcut were rerun with the original verifiers only |
| Annulus (Lemma 7) and the k = 9 exceptions | `disk.py` (the disk of radius 399/500, 3207 terminal squares) and `last.py` |
| Theorems 3 and 4 | proofs in the paper, checked line by line; no code |
| Remark after Theorem 2 (113 reciprocal polynomials of degree 14 to 34, 110 excluded) | `verify/sparse/allrank`, `weightsall.jsonl`, checked in Arb by `verify/sparse/check_arb.py` (Codex's `verifyweights.check` at k = 9 for each saved record); rechecked by `verify/independent/sparse/recheck_r5.py` (mpmath at 60 digits, a floating-point recheck rather than an interval certificate; smallest margin 0.0045; asserts exactly 110 distinct exclusions and the unresolved rows 39, 73, 90) |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/certificates/`: the five half-words (`k5short.txt`, `k5.txt`, `k6.txt`, `k7.txt`, `k8.txt`; each word is
  the file followed by its reversal) and Codex's checker.
- `verify/degree14/`: Codex's enumeration, filter, energy, weight and modular programs, the survivor list `allpass`,
  the certificates `w10.*`–`w21`, the lists `a10`–`a21`, the logs, and copies of the half-words and of the degree-30
  candidate `input9` that `audit4.py` reads.
- `verify/independent/`: Claude's programs and outputs (`degree14/polys_le13`, `polys14` are its survivor lists).
- `verify/sparse/`: the 113 reciprocal candidates (109 with coefficients in {−1, 0, 1}, rows 19, 21, 56 and 80 with a
  coefficient ±2) and the saved weights for the remark.

## Reproduce

Python 3.10 or later (python-flint 0.9.0 needs it) with SymPy, mpmath, NumPy and python-flint for the Arb checks;
a C/C++17 compiler.
Do not run the checks with `python -O`: they use `assert`.

```
cd verify/independent && python3 -I claude_check_cats.py                       # ends "ALL OK"
cd degree14 && python3 -I compare_survivors.py                                  # "IDENTICAL"
cd ../sparse && python3 -I recheck_r5.py ../../sparse                           # 110 excluded, margin 0.0045
cd ../../sparse && python3 check_arb.py                                         # Arb: 110 of 113 excluded
cd ../certificates && python3 certificates.py | diff - certificates.log         # no output
cd ../degree14 && python3 audit4.py && python3 disk.py && bash finish.sh        # disk prints 3207; finish.sh reruns
                                                                                # last, verifyweights, top, fourier, direct;
                                                                                # its output equals finish.log; under a minute
```

The full enumeration takes many CPU hours and writes several hundred MB of lists:

```
cd verify/degree14
clang++ -std=c++17 -O3 search.cpp -o search && clang++ -std=c++17 -O3 quick.cpp -o quick && clang++ -std=c++17 -O3 ene.cpp -o ene
for d in $(seq 2 14); do ./search "$d" > "list$d"; done
python3 filter.py $(seq 2 13) > small.passed && ./ene < small.passed
python3 filter.py 14 > large.passed && ./quick < large.passed
cat small.passed large.passed | sort > allpass.new && sort allpass | cmp - allpass.new
```

Claude's independent enumeration covers degrees 2 to 14 and is resumable: build `enum` (`cc -O2 -o enum enum.c -lm`),
then run `verify/independent/degree14/run.sh` (degree 14 took about two days on four cores; progress from
`status.sh`). It exits nonzero if any unit fails and writes `parts/ALLDONE` only when every unit is done.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
