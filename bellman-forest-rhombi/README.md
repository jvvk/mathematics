# Bellman's lost-in-a-forest problem for every rhombus

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Six shortest escape paths for rhombi of side one, drawn in red in width units: at 50 degrees (arcs and a horizontal join) and 35 degrees (two segments per half), the equilateral V at 20 degrees, arc paths at 8.5 and 6.5 degrees, and a many-link path at 1 degree, each labelled with its length divided by the width."></p>

<p align="center"><b>The shortest path that is sure to leave a rhombus-shaped forest, found for every rhombus.<br>Divided by the width, it tends to Zalgaller's constant for the strip as the rhombus gets thin.</b><br><sub>Bellman (1956) · computer-assisted proof, every range checked twice by independent code</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="proofs">proofs</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A hiker lost in a forest knows its shape and size but not where they are or which way they face. Bellman asked in 1956 for the shortest path that is certain to reach the edge. For a convex forest this is the escape length $`E`$: the shortest curve that fits in the interior under no rigid motion. For a rhombus with acute angle at least $`60^\circ`$ the answer is the long diagonal, by the theorem of Finch and Wetzel on fat forests, and Amano settled the $`30^\circ`$ rhombus in December 2026. Every other rhombus was open.

**Result.** Let $`R_\alpha`$ be the rhombus of side one and acute angle $`\alpha`$. For every $`\alpha\in(0^\circ,60^\circ]`$, $`E(R_\alpha)`$ is determined, with or without reflections (for a rhombus the two agree).

- On $`[4.823^\circ,60^\circ]`$ the answer is one of seven explicit prescriptions (straight links and unit circular arcs, fixed by one to three real equations), separated by nine changes located to at least eight decimals in degrees.
- $`E=2\sin\alpha\,\sec(30^\circ-\alpha/2)`$, the equilateral V, on $`[\alpha_6,30^\circ]`$ with $`\alpha_6\approx9.6282186^\circ`$; at $`30^\circ`$ this is Amano's $`\sqrt6-\sqrt2`$. At $`45^\circ`$, $`E=1.452695351850\ldots`$.
- Below $`4.823^\circ`$ the answer is the least of finitely many explicit values at real roots of systems in at most six unknowns, a list whose size is bounded independently of $`\alpha`$. The optimal path changes from four links to eight links and two arcs at $`4.79621277094^\circ`$, and the number of links grows without bound as $`\alpha\to0`$.
- $`E/\sin\alpha\to2.2782916414\ldots`$, Zalgaller's escape length for the unit strip.

Every lower bound comes from one positive-variation inequality and a finite measure on directions, and every upper bound is an explicit path.

**Prior work on the method.** The measure bound is a measure form of Amano's weighted-width lemma (his Lemma 4), an analogue of the summation-by-parts ledger of Temerev and Doria for the golden gnomon (arXiv:2607.24483; theirs orders contacts in time, ours by angle), and the reduction of a competitor to a convex polygon is Zalgaller's Lemma 1 (1961). The paper credits each where it is used. Deng (arXiv:2611.36757) computed numerical rhombus paths at sixteen angles; ours agree with or improve on them.

Preprint v1, 1 January 2027; not peer reviewed. Archived at Zenodo, [doi:10.5281/zenodo.25881109](https://doi.org/10.5281/zenodo.25881109) (tag `bellman-forest-rhombi-v1`); Hexagon [2701.01001](https://hexagonmath.org/2701.01001). Status: **verified by computation**. Every range was certified in interval arithmetic (python-flint Arb) by the first certificates, and certified a second time by independent code written from the proof text alone, reusing the integer weight files only as data. Below $`4.823^\circ`$ the analytic steps of the proof (localisation, the cut charges, the spacing and position theorems, the finite root rule) were checked by hand, every numerical inequality was recertified from the true functions on closed cells, and the global exclusions at the sample angles were rerun, not recertified. Nothing is formalised in Lean.

The author used AI tools in this work. OpenAI's Codex (GPT-6.3-Astra) found every formula, path and measure, wrote the proof sections and the first certificates in five rounds, and refereed the draft and the fixes. Anthropic's Claude (Opus 5.5) wrote the independent check, found three discrepancies in the proof texts (none in the mathematics; see the correction note in `proofs/rh2.md` and the paper, Section 5), and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf`, and `make_fig_paths.py`, which draws Figure 1 (`fig_paths.pdf`) and `visual.svg` from the path builders and the round-6 witness files.
- `proofs/`: the proof sections cited by the paper. `rh1.md` ($`[9.75^\circ,60^\circ]`$), `rh2.md` ($`[8.05^\circ,9.75^\circ]`$, with a correction note at the top), `rh3.md` ($`[5.9^\circ,8.05^\circ]`$), `rh5.md` ($`[4.823^\circ,5.9^\circ]`$), `rh6.md` ($`(0,0.085]`$ radians). Round 4 was a finiteness reduction below $`5.9^\circ`$, superseded by rounds 5 and 6 and not used.
- `verify/certificates/` (Codex): the five rounds as delivered, `RH1`, `RH2`, `RH3`, `RH5`, `RH6`, each with its `REPORT.md` (the same text as `proofs/`), certificate scripts, integer weight files and logs. RH2 and RH3 carry copies of the earlier rounds they import (`round1/`, `round2/`); `exploration/`, `experiments/`, `exploratory/` and `discovery/` hold the search that found the formulas and are not part of the proof. Entry points: `RH1/verify.py` and `pairs.py`; `RH2/analytic.py`, `boxes.py`, `extend.py`, `last.py`; `RH3/check.sh`; `RH5/check.sh`; `RH6/check.sh`. The round-6 scripts `evaluate.py` and `witness.py` do not validate their command-line arguments; run them only as `check.sh` does.
- `verify/independent/` (Claude, sharing no code with the certificates): one script per check, `PROGRESS.md` (what each check covers and its result), `COVERAGE.md` (every assert of the round-6 constants and counts scripts mapped to the claim of `rh6_uniform.py` that certifies it), `logs/` (the output of each run in this folder layout), the mutation suites `mutants_*.toml` with their results, and `mutate.py`, the runner. `progress_*.json` are the recorded results of the resumable checks; delete them to rerun from scratch (`rh6_uniform.py` also discards them when its source changes).

| Range | Independent check | Result |
|---|---|---|
| $`[30^\circ,60^\circ]`$ | `rh1_cold.py`, `rh1_analytic.py` | roots, three transitions and sign conditions on 700 + 2400 angle cells |
| $`[9.75^\circ,30^\circ]`$ | `cert_rh1.py`, `rh1_six.py` | six-direction certificate box by box, same counts as the first (14,063 corners) |
| $`[8.05^\circ,9.75^\circ]`$ | `cert_rh2.py`, `rh2_analytic.py`, `rh2_cold.py` | 50 row-pair cubes, 39,720 interpolation boxes; Krawczyk arc root on 1601 cells |
| $`[5.9^\circ,8.05^\circ]`$ | `cert_rh3.py`, `rh3_analytic.py`, `rh3_cold.py`, `rh3_rows.py`, `rh3_local7.py` | 164 certificate cubes, 49,112 interpolation boxes; roots, switches, local bounds |
| $`[4.823^\circ,5.9^\circ]`$ | `cert_rh5.py`, `rh5_analytic.py`, `rh5_paths.py` | 25 files, 118,256 interpolation boxes; 2,767,416 local boxes |
| $`(0,4.823^\circ]`$ | `rh6_uniform.py`, `rh6_paths.py`, `rh6_E.py`, `rh6_P.py`, `rh6_lp.py`, `rh6_lp_cont.py` | uniform inequalities on closed cells of $`[0,0.085]`$; witness paths at six angles; falsification searches |

Mutation suites (planted stronger, false claims; each must be rejected), run in this layout: `rh1_analytic` 4/4, `rh2` 7/7, `rh2_analytic` 6/6, `rh3` 8/8, `rh5` 5/5, `rh6` 5/5, `rh6_uniform` 14/14; `rh3_analytic` 8/8 and `rh5_analytic` 4/4 were run on the same files before staging (logs included).

## Reproduce

Requirements: Python 3.11 or later with python-flint (tested with 0.9), mpmath, NumPy, SciPy and Matplotlib; LaTeX. Run Python with assertions enabled (never `-O`).

```
cd verify/independent
python3 rh6_uniform.py                  # about 45 s: ALL CERTIFIED
python3 cert_rh1.py && python3 cert_rh2.py && python3 cert_rh3.py && python3 cert_rh5.py   # about 1 minute
python3 rh1_analytic.py && python3 rh2_analytic.py && python3 rh3_analytic.py              # seconds each
python3 rh5_analytic.py                 # about 5 minutes
python3 rh1_cold.py && python3 rh1_six.py && python3 rh2_cold.py && python3 rh3_cold.py    # a few minutes
python3 rh3_rows.py && python3 rh3_local7.py && python3 rh5_paths.py && python3 rh6_paths.py
python3 mutate.py mutants_rh6_uniform.toml   # likewise the other suites
cd ../certificates/RH6 && sh check.sh        # the first certificates: RH3, RH5 likewise; RH1, RH2 as above
cd ../../../paper && python3 make_fig_paths.py && latexmk -pdf note.tex
```

## Licence

Text and figures CC BY 4.0; code MIT.
