# Bellman's lost-in-a-forest problem for every right triangle

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Six right triangles with hypotenuse one, each with its shortest escape path drawn in red at the rotation where it fits most nearly: three without reflections (k = 0.24, 0.36, 0.5) and three with reflections (k = 0.358, 0.69, 0.968)."></p>

<p align="center"><b>The shortest path that is sure to leave a right-triangular forest, found for every right triangle,<br>with reflections allowed and, in explicit form, with rotations only. Without reflections the 30-60-90 triangle needs (3√2 − √6)/2 at hypotenuse one.</b><br><sub>Bellman (1956) · computer-assisted proof, checked twice by independent code; three generic lemmas in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A hiker lost in a forest knows its shape and size but not where they are or which way they face. Bellman asked in 1956 for the shortest path that is certain to reach the edge. For a convex forest this is the shortest curve that cannot be moved inside it by a rigid motion. One may allow rotations and translations only (the escape length $`E_+`$), or reflections too ($`E_{\rm both}`$). Among triangular forests, exact answers were known only for isosceles ones: the equilateral triangle, isosceles triangles with base angles between $`45^\circ`$ and $`60^\circ`$, and the golden gnomon. Every right triangle other than the isosceles one is outside them. For an isosceles triangle the two conventions agree; for a scalene one they need not.

**Concurrent work.** An anonymous manuscript, [kumoricc1222/bellman-so2-triangles](https://github.com/kumoricc1222/bellman-so2-triangles/tree/121adaa2049f8f9349ba78297aa73d5f1e8e5db2) (31 December 2026), claims $`E_+`$ for every triangle, by a procedure that decides one scalene shape at a time. It does not treat reflections. We found it on the day of release, after this work was complete. Its 3-4-5 value agrees with ours at $`k=3/4`$ to 40 digits. So our $`E_+`$ half is, in substance, covered by that claim; new here are $`E_{\rm both}`$ for every right triangle (to our knowledge the first exact answer with reflections for any scalene triangle) and the explicit piecewise form of $`E_+`$ across the whole family.

**Result.** Put the hypotenuse at one and let $`t\le45^\circ`$ be the smaller acute angle, $`k=\tan t`$. For every $`k\in(0,1]`$, both $`E_+(k)`$ and $`E_{\rm both}(k)`$ are determined. Except on the central reflection range below, they are given piecewise, by explicit algebraic and trigonometric systems with certified root selection, on finitely many ranges separated by 47 changes of prescription (28 without reflections, 19 with them), each bracketed by rationals. On that one short reflection range, $`[k_-,k_+]\subset[.36315,.37151]`$, the answer is instead an explicit absolutely convergent series of values of finite linear programs, and no optimal path is given there. Closed forms include

- $`E_+=(3\sqrt2-\sqrt6)/2=0.89657547\ldots`$ for the 30-60-90 triangle without reflections (with them, $`E_{\rm both}=0.911849\ldots`$),
- $`E_+=3k/\sqrt{9k^2+1}`$ for $`.78498\le k\le1`$, and $`E_{\rm both}=3/\sqrt{9+k^2}`$ for $`.9695\le k\le1`$,
- $`3/\sqrt{10}`$ at $`k=1`$ under both conventions (the known isosceles right value $`3/\sqrt5`$ for legs one).

Outside the central reflection range $`[k_-,k_+]`$ every lower bound comes from one projection lemma and a finite measure on rotations, and every upper bound is an explicit path of segments and circular arcs whose escape is checked at every rotation.

Preprint v1, 1 January 2027; not peer reviewed. Archived at Zenodo, [doi:10.5281/zenodo.25859402](https://doi.org/10.5281/zenodo.25859402) (tag `bellman-forest-right-triangles-v1`); Hexagon [2701.00276](https://hexagonmath.org/2701.00276). Status: **verified by computation, partly in Lean**. Every range but the central one is certified in interval arithmetic (the central one by exact integer witnesses), and the whole was certified a second time by independent code that shares no code with the first; the second check found one error in a first certificate and repaired it (see the paper, Section 4.2). Two kinds of step are checked only by high-precision numerics, not certified: the identification of the two systems at 13 of the changes of prescription (hand reductions confirmed by 50-digit Newton solves), and the tight-family identities of two proof sections (random-point tests at 60 digits). The paper says so where they occur. Lean 4 proves the three generic lemmas behind every certificate (the support test, the interpolation step and the summation-by-parts bound); the range-by-range statements are not formalised.

The author used AI tools in this work. OpenAI's Codex (GPT-6.3-Astra) found every formula, path and measure, wrote the proof sections and the first certificates in four rounds, and refereed the draft. Anthropic's Claude (Opus 5.5) wrote the independent check, found and repaired the error, wrote and mutation-tested the Lean, and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` and `make_visual.py`, which draws `visual.svg` from the round-4 path builders.
- `verify/certificates/` (Codex): the four rounds as delivered. `RT1/` (direct, $`.7\le k\le1`$, and near $`30^\circ`$), `RT2/` (direct on $`[.5203,1]`$; with reflections on $`[.46822,.627]`$), `RT3/` (the thin range below $`.23321`$ and $`.35274`$, the slope range $`[.51134,.5203]`$, the middle and cap reflection ranges, and $`[.9695,1]`$), `RT4/` (the direct range $`[.23321,.51134]`$ in four sections, the overlap and central reflection ranges $`[.35274,.38026]`$, and the high reflection range $`[.66156,.9695]`$). Each round has its proof sections (`*.md`) and its certificate scripts and logs. RT1 has `README.md` and `proof.md`; RT2, RT3 and RT4 have a `REPORT.md`. The entry points are `RT1/verify.py` (with `near30.py`, `examples.py`, `table.py`), `RT2/verify_all.sh`, `RT3/verify.sh` and `RT4/verify.sh`; RT2 and RT4 carry copies of the earlier rounds they import.
- `verify/independent/` (Claude, sharing no code with the certificates; the certificates' weight tables are read as data only): one script per check, its result file (`*.json`) and log, `COLDCHECK.md` (the full log of the second check: what was re-derived by hand, what was recertified, every control, and the error found), `run_all.sh`, which reruns every certification, `validate.py`, which checks each result file against a schema of the verdicts it must contain (every verdict, every control, positive counts and the coverage of each sweep), with its self-test `validate_selftest.py` (17 planted bad results, all rejected), `deps.py`, which versions each check by its code and input data, and `final_logs/FINAL_STATUS.tsv`, the consolidated status record (74 checks and the self-test, all clean).
- `lean/`: the Lean project; `lean/README.md` maps the paper's lemmas to Lean names.

## Reproduce

Requirements: Python 3.11 or later with NumPy, SciPy, SymPy, mpmath, python-flint and Matplotlib; `zsh` and a `timeout` command (GNU coreutils; macOS needs one installed); Lean via `elan`; LaTeX. Run Python with assertions enabled (never `-O`).

```
cd verify/independent && zsh run_all.sh status     # what has been run
zsh run_all.sh rt1_rigorous direct_tight_num cent_lp_check   # a few minutes each
zsh run_all.sh all                                  # every certification, about 13 hours on one core
zsh run_all.sh report                               # final_logs/FINAL_STATUS.tsv: every check's last run, revalidated
python3 validate_selftest.py                        # planted bad results, all rejected by validate.py
cd ../certificates/RT1 && python3 verify.py && python3 near30.py && python3 examples.py && python3 table.py
cd ../RT2 && sh verify_all.sh                      # likewise ../RT3/verify.sh and ../RT4/verify.sh (hours)
cd ../../../lean && lake exe cache get && lake build
lake env lean CheckClaims.lean                      # 3 theorems, standard axioms only
cd scripts && python3 mutate.py mutants.toml        # 8 of 8 rejected
cd ../../paper && python3 make_visual.py && latexmk -pdf note.tex   # figures first
```

## Licence

Text and figures CC BY 4.0; code MIT; vendored Lean files keep their own licences (see `lean/LICENSES`).
