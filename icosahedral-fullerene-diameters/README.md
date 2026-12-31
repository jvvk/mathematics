# The diameter of every icosahedral fullerene

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A staircase grid of cells for 0 ≤ i ≤ 12 and 1 ≤ j ≤ 60: blue cells along the diagonal and below a line of slope about 2/11 where the Andova–Škrekovski bound holds, orange cells in between where it fails."></p>

<p align="center"><b>The diameter of the icosahedral fullerene G<sub>i,j</sub> is 10i − 1 when j = i, 2i + 6j − 1 when j ≥ 3i, and max(6i + 4j, 2i + 6j, ⌊N/3⌋) in between, with N = min(8i + 18j + 1, 16i + 14j − 1) − [j ∈ {2i − 1, 2i}]. The Andova–Škrekovski bound holds exactly when j ≤ i + 1 or 2j ≥ 11i − 6.</b><br><sub>Fills every blank of Table 2 in Silva, Nicodemos, Ponciano and Dantas, MATCH 96 (2026), and corrects four of its entries.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The icosahedral fullerenes G<sub>i,j</sub> (0 ≤ i ≤ j, j > 0) come from the Goldberg–Coxeter construction and have
n = 20(i² + ij + j²) vertices; G<sub>1,1</sub> is C<sub>60</sub>. Their diameters were proved on the lines i = 0 and
i = j (Andova and Škrekovski 2013) and j = ki with k ≥ 3 (Silva et al. 2026), and stated, with only the lower bound
proved, for i = 1 and j = i + 1 (Nicodemos 2017; Dantas, Linder, Nicodemos and Silva 2020). The 2026 table of the cases i ≤ 5, j ≤ 25 left 59 of its 140 entries blank.

- **Theorem 1.** For all 0 ≤ i ≤ j with j > 0, with L = 6i + 4j, H = 2i + 6j and N as above:
  diam G<sub>i,j</sub> = 10i − 1 if j = i; 2i + 6j − 1 if j ≥ 3i; max(L, H, ⌊N/3⌋) if i < j < 3i.
  In particular diam G<sub>i,2i</sub> = ⌊(44i − 2)/3⌋.
- **Theorem 2.** diam G<sub>i,j</sub> ≥ ⌊√(5n/3)⌋ − 1 if and only if j ≤ i + 1 or 2j ≥ 11i − 6.

Consequences for the 2026 paper: four entries of its Table 2 are corrected ((1,2), (3,6), (4,8), (5,10) are 14, 43, 58,
72); its Conjecture 3 (additivity over splittings into two multiples) is false, by its own entries at (2,6); the 2023
conjecture it quotes as Conjecture 2 is false at k = 2 for every i ≥ 3; and its claim that G<sub>i,ki</sub> violates the
bound exactly for k ∈ {2, 3, 4, 5} holds only for i ≥ 7.

Theorem 1 is computer-assisted. The surface is cut into 50 lattice pieces; for each source piece a finite list of
unfoldings defines a function that equals graph distance as soon as it passes two local tests (Proposition 4, proved
by hand). The tests and both bounds become finitely many systems of linear inequalities with i and j unbounded, and
a short exact-arithmetic program refutes each one. Theorem 2 is proved by hand from Theorem 1.

Preprint v1, 31 December 2026; not peer reviewed. Archived at Zenodo,
[doi:10.5281/zenodo.25831522](https://doi.org/10.5281/zenodo.25831522) (tag `icosahedral-fullerene-diameters-v1`); Hexagon
[2612.13265](https://hexagonmath.org/2612.13265) (screening). The author used AI tools in this work: OpenAI's Codex
(gpt-6.3-astra) found the formula, the piece decomposition (which, it turned out, is in Gailiunas, *Twisted Domes*,
Bridges 2004), the unfoldings, the far pairs and the second certificate,
wrote both verifiers and proved Theorem 2; Anthropic's Claude (Opus 5.5) built the independent construction and ran the
breadth-first searches, read and tested the verifiers with planted errors, rechecked the proof of Theorem 2, and drafted
the text, as described in the paper's acknowledgement. The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, upper and lower bounds (Sections 3–5) | `verify/certificate/check.py` with the 261 stored unfoldings in `images.py`; exact integer arithmetic, standard library only, about 10 s |
| Cross-check of Theorem 1 from a uniform rule (walks of at most seven steps) instead of stored unfoldings | `verify/certificate-walks/check.py`, about 3 s; it tests only walks anchored at the source pieces and 40 source–target cases for the upper bound, with no written coverage argument, so the theorem rests on the first verifier |
| The verifiers can fail | 16 planted errors, all rejected (`verify/mutants/`): wrong claims, numerators, lower bounds, rotation action, face orientation, translation, three deleted unfoldings, six-step walks |
| The encoding of the surface | `verify/independent/`: a separate construction from barycentric coordinates (no shared code) and breadth-first search; agrees with Theorem 1 on all 594 graphs with j ≤ 33, 22 graphs with j = 34 and 15 region-boundary graphs at j = 37, 40, 44; `check_structure.py` re-runs the construction's vertex-count and degree assertions on every graph of the j ≤ 33 sweep |
| Theorem 2 | proved by hand in the paper; `verify/independent/check_bound.py` compares it with exact integer square roots for every pair with j ≤ 3000 |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/certificate/`: the verifier (`check.py`, `linear.py`), the unfoldings (`images.py`) and the recorded output.
- `verify/certificate-walks/`: the second verifier and its output.
- `verify/independent/`: Claude's construction (`claude_diam.py`), the breadth-first comparison (`check_formula.py`) and
  its recorded outputs, the structure pass (`check_structure.py`) and the bound check (`check_bound.py`).
- `verify/mutants/`: the mutation runner, three suites and their runs.

One line of each `linear.py` was changed for the release: an unrefuted system now raises `AssertionError` instead of
`ValueError`, so that the mutation runner counts it as a rejection. After the referee review, `certificate/check.py`
refuses to run under `python -O` (which would skip its assertions), the sweep's construction checks the vertex count
and degrees, `check_bound.py` exits nonzero on a disagreement, and the image suite counts only an `AssertionError` as a
rejection. What the verifier accepts is unchanged.

## Reproduce

Python 3.9 or later for the verifiers (standard library only); NumPy and SciPy for the breadth-first search; Python
3.11 or later for the mutation runner.

```
cd verify/certificate && python3 -B check.py              # four lines ending "lower passed; 245 calls, 0 integer splits"
cd ../certificate-walks && python3 -B check.py            # ends "lower passed; 307 calls, 0 integer splits"
cd ../independent
python3 -B check_formula.py 14                             # 119 graphs, mismatches 0; about a minute
python3 -B check_formula.py 33                             # all 594 graphs with j <= 33; about 40 minutes
python3 -B check_structure.py 33                           # "structure failures 0"; about 3 minutes
python3 -B check_bound.py 3000                             # "disagreements 0"
cd .. && python3 -I mutants/mutate.py mutants/certificate.toml && python3 -I mutants/mutate.py mutants/images.toml \
  && python3 -I mutants/mutate.py mutants/walks.toml   # a few minutes; stops at the first suite that fails
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
