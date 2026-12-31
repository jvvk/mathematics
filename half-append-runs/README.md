# How late can a run of seven ones appear in the half-append word?

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The first 64 letters 0010110111010111011010111011110... of the half-append word, with runs of ones shaded by length and red marks where each appended block starts its run."></p>

<p align="center"><b>In the word 001, 00101, 00101101, … (append the second half each time), a run of seven ones, if there is one, starts after position (3/2)<sup>2<sup>30</sup>+2946</sup> &gt; 10<sup>189077068</sup>.</b><br><sub>MathOverflow 177996 (2014); OEIS A242018, A242020.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Start with 001 and repeatedly append the suffix of the current word that starts at index ⌊length/2⌋. Runs of
1, …, 6 ones first appear at positions 2, 4, 7, 26, 27308 and at a 520-digit position (OEIS A242020). Whether runs of
every length occur was asked on MathOverflow in 2014 and is still open.

- **Reduction.** The run created at the n-th join has length one more than the run created at join p(Dₙ − 1), where
  p(x) is the last index in the greedy expansion of x in the appended lengths D₋₁ = 1, D₀, D₁, … (index −1 stands for
a run of length 0) So runs of every length occur
  exactly when these parent chains are unbounded.
- **Theorem.** With λ = √(2 + √2) = 1.8477…, the first run of seven ones starts after (3/2)^(2³⁰ + 2946), and the first
  run of k ≥ 8 ones after (3/2)^(1.05 (2³⁰ + 2888) λ^(k−7)).

The proof combines an exact certificate for the first 2³⁰ steps of the orbit of 1 under x ↦ {3x/2} with a
potential argument on the digits of that orbit. It is a lower bound only: it does not decide whether a run of seven
exists. It improves the bound P₇ > 10⁴⁰⁶⁷⁷ found on Code Golf (challenge 35209); the reduction is a case of the greedy-expansion chains of
Barat, Downarowicz and Liardet (2002), and the digits of the orbit are the Rényi expansion of 1 in base 3/2,
whose remainder numerators are OEIS A058842, as credited in the paper. The orbit test and the potential argument are new.

Preprint v1, 31 December 2026; not peer reviewed. The author used AI tools in this work: OpenAI's Codex
(gpt-6.3-astra) found the reduction, the orbit test, the potential argument and the orbit certificate program;
Anthropic's Claude (Opus 5.5) checked the proofs, wrote the independent checks and drafted the text, as described in
the paper's acknowledgement. The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Reduction (Lemma 2) | `verify/independent/claude_check_runs.py` (Claude) compares the recursion with the directly built word through 40 joins (length 40,360,464): no mismatch |
| Orbit certificate, min(xᵥ, 1 − xᵥ) > 2⁻⁵¹ for v ≤ 2³⁰ | `verify/orbit_r4.cpp` (Codex; GMP, exact block composition), run once by each model with the same checksum (`orbit30.out`, 406339331), and to 2²⁸ (`orbit28.out`); the first 2¹⁴ steps also by exact rationals in `claude_check_runs.py` |
| Potential transitions (Section 4) | `verify/check_r4.py` (exact rational endpoint checks; smallest margin about 0.0015); every transition also re-derived by hand |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: the orbit program and outputs, `check_r4.py` with its helpers `small.py` and `verify.py`, and
  `independent/` with Claude's check.

## Reproduce

Python 3.9 or later (do not run the checks with `python -O`: they use `assert`); a C++17 compiler and GMP for the
orbit certificate.

```
cd verify
python3 check_r4.py | diff - check_r4.out                         # no output; a few seconds
python3 -I independent/claude_check_runs.py                        # "(a) ... mismatches 0" and "(b) ... MATCH"; exit 0
c++ -O3 -std=c++17 orbit_r4.cpp -lgmpxx -lgmp -o orbit_r4          # add -I/-L for your GMP if needed
./orbit_r4 28 | diff - orbit28.out                                  # no output; under a minute
./orbit_r4 30 | diff - orbit30.out                                  # no output; about three minutes
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
