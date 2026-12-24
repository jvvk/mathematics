# Every digraph of large order n with at most 2n−4 arcs packs with itself

<!-- visual:start -->
<p align="center"><b>For every large n, the vertices of any digraph of order n with at most 2n−4 arcs can be permuted so that no arc lands on an arc, and 2n−4 cannot be raised.</b><br><sub>Żak's Conjecture 13 (attributed to Benhocine and Wojda) proved for n ≥ 2^(20·10^2100) · exhaustive check for 4 ≤ n ≤ 9 · MathOverflow 266367</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A digraph D packs with itself if some permutation σ of its vertices carries no arc of D onto an arc of D. Let
f_D(n) be the largest m such that every loopless digraph of order n with at most m arcs (opposite arcs allowed)
packs with itself. It was known that f_D(n) ≤ 2n−4 and, by Görlich and Żak (SIAM J. Discrete Math. 24 (2010)),
that f_D(n) = 2n − o(n). The question was asked on [MathOverflow 266367](https://mathoverflow.net/q/266367) in 2017.

- **Theorem 1.** For every n ≥ N = 2^(20·10^2100), every digraph of order n with at most 2n−4 arcs packs with
  itself, so f_D(n) = 2n−4. This confirms, for all large n, Conjecture 13 of A. Żak (Discrete Math. 329 (2014)),
  which he attributes to Benhocine and Wojda (1985). Proof: paper, Sections 3 to 6.
- **Theorem 2.** f_D(n) = 2n−4 for 4 ≤ n ≤ 9, by exhaustive computation (Section 7, Table 1). The cases n ≤ 6
  also follow from the literature; for 7 ≤ n ≤ 9 we know of no earlier proof.

The proof fixes the images of a bounded number of high-degree vertices by hand and completes the permutation
with the lopsided local lemma for random bijections. The hard digraphs are near-stars, where one vertex sends to
or receives from almost every other vertex.

Preprint v1, 22 December 2026; not peer reviewed. Zenodo:
[doi:10.5281/zenodo.25541514](https://doi.org/10.5281/zenodo.25541514), identical to this folder at tag
`self-packing-digraphs-v1`. Hexagon: [2612.06178](https://hexagonmath.org/2612.06178). The author used AI tools in this work. Codex (OpenAI, model gpt-6.3-astra) found the
proof of Theorem 1, wrote `census.cpp`, `four.py` and `types.py`, and refereed the draft twice. Claude (Anthropic,
Opus 5.5) checked every step of the proof by hand, wrote the census and the independent finite checks, and drafted
the paper. The author is responsible for its content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1 (Sections 3 to 6) | proved in the paper; checked by hand and by two referee reviews; not formalised |
| Lemma 8 and the four-vertex step of Section 5.2 | two programs with no shared code (`indep_finite.py`; `four.py`, `types.py`) |
| Theorem 2 (Section 7, Table 1) | nauty-based census and an independent census without nauty, both exhaustive |
| All of the above computations | 16 planted errors, all rejected |

## Contents
- `paper/`: selfpacking.tex and selfpacking.pdf.
- `verify/census/`: the census for Theorem 2, using nauty (geng, directg).
  - `strong.c`: n <= 8. Outputs `n4.txt` ... `n8.txt`; the last line of each is the summary.
  - `fpf.c` with `census9.sh`: n = 9 in 64 resumable parts, outputs `n9/part0.txt` ... `part63.txt`, one
    summary line each (some parts are empty).
  - `status9.sh --check`: exits 0 only if all 64 parts are valid, with no failure, totalling 868,807,131.
  - Both programs exit 1 if any digraph fails to pack or if the number with no fixed-point-free packing differs
    from the expected count (19 at n = 5, 3 at n = 6, 0 otherwise).
- `verify/independent_census/census.cpp` and its output `census.txt`: an independent check written without nauty.
  It enumerates undirected graphs up to isomorphism and, for each, every choice of doubled edges and every
  orientation of the rest, weighted by orbit size, so it covers every labelled digraph. It exits 1 unless the
  weighted totals equal C(n(n-1), m), no digraph fails to pack, and the fixed-point-free exceptions are exactly
  19 classes at (n, m) = (5, 6) and 3 at (6, 8).
- `verify/finite_steps/`: `indep_finite.py` (part A: the finite check in Lemma 8; part B: the four-vertex check
  in Section 5.2; output `indep_finite.txt`) and Codex's `four.py` and `types.py`, written separately for the same
  two checks. Each exits 1 on any failure. `paper_counts.py` reproduces the failure counts the paper reports for
  the weakened checks (112 and 38) and exits 1 unless they match exactly.
- `verify/mutations/`: four mutation suites run by `mutate.py`. Some mutants plant a stronger, false claim (for
  example "every digraph with 2n-3 arcs packs", or the four-vertex check with only three preimages); others break
  the implementation (fixed points allowed in the fixed-point-free search, reverse arcs unchecked) or change an
  expected count. A rejection counts only with exit status 1 and the checker's own FAIL line; a compiler error,
  crash or timeout is inconclusive and fails the suite. 16 mutants, all rejected; all controls pass.
- No Lean formalisation accompanies this result.

## Reproduce
Requirements: Python 3.11+, a C and a C++17 compiler, and nauty's `geng` and `directg` on PATH.

```
#!/usr/bin/env bash
set -euo pipefail

# finite checks (each under a minute)
python3 -I verify/finite_steps/indep_finite.py
python3 -I verify/finite_steps/four.py
python3 -I verify/finite_steps/types.py
python3 -I verify/finite_steps/paper_counts.py

# census, n = 4..8 (n = 8 is the slowest; its output n8.txt is shipped)
cd verify/census
cc -O2 -o strong strong.c
cc -O2 -o fpf fpf.c
for n in 4 5 6 7 8; do
  e=0; [ $n = 5 ] && e=19; [ $n = 6 ] && e=3
  geng -q $n | directg -q -e$((2*n-4)) | ./strong 0 $e > n$n.txt
done

# census, n = 9: validates the shipped parts (rerunning a missing part takes hours)
bash census9.sh 3
cd ../..

# independent census (about 10 seconds)
c++ -std=c++17 -O2 -DNDEBUG -o census verify/independent_census/census.cpp
./census > census.out
diff census.out verify/independent_census/census.txt

# mutation suites (a few minutes)
cd verify/mutations
for s in finite_steps census_c census_cpp status9; do python3 -I mutate.py $s.toml; done
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
