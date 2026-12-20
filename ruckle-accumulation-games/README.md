# Ruckle's accumulation game conjecture holds when n − k ≤ 6

[Paper](paper/ruckle.pdf) · [GitHub tag ruckle-accumulation-games-v1](https://github.com/jvvk/mathematics/tree/ruckle-accumulation-games-v1/ruckle-accumulation-games)

Preprint v1, 18 December 2026. Not peer reviewed. Contributed by Vamshi Jandhyala. Hexagon: [2612.03950](https://hexagonmath.org/2612.03950). Zenodo: [doi:10.5281/zenodo.25462262](https://doi.org/10.5281/zenodo.25462262), identical to this folder at the tag `ruckle-accumulation-games-v1`.

<!-- visual:start -->
| Locations removed by the searcher, r = n − k | n covered | How |
|:---|:---|:---|
| r ≤ 5 | every n | finite band r+2 ≤ n ≤ 4r−1 by 53 certificates; n ≥ 4r by MMS |
| r = 6 | every n | band 8 ≤ n ≤ 19 by 21 certificates; n ≥ 20 by MMS (Hartke–Stolee f(6) = 20) |
| r = 7 | n ≥ 23 | MMS (Hartke–Stolee f(7) = 23); open for 9 ≤ n ≤ 22 (except r ∣ n or k ∣ n) |
| r ≥ 8 | n ≥ 4r | MMS (2026 preprints, not yet refereed); open for r+2 ≤ n ≤ 4r−1 (except r ∣ n or k ∣ n) |

Every step of the conjectured value function in the finite band is settled by a classical argument or by a branch-and-bound certificate checked in exact arithmetic by two programs that share no code.
<!-- visual:end -->

## Result

In Ruckle's accumulation game a hider spreads a total amount h of material over n locations, and a searcher removes r of them; the hider wins if the k = n − r locations left hold at least one unit. Kikuta and Ruckle conjectured in 2002 that some uniform spread (h/m on each point of a random m-set) is always optimal for the hider. Leong, Dimakis and Ho conjectured the same statement in 2012 as the optimality of symmetric allocations in distributed storage.

**Theorem.** The conjecture holds for all n, all h > 0 and all k with n − k ≤ 6.

The proof reduces the game to the largest family of k-sets with fractional cover number below h. For n ≥ 4r, the Manickam–Miklós–Singhi (MMS) inequality settles every h at once; the instances needed here (r ≤ 6) are the computer-assisted thresholds of Hartke and Stolee (2014), and for n ≥ 4r also the three 2026 preprints that prove MMS in general. The new part is the finite band below that threshold: 64 steps for r ≤ 5 and 32 for r = 6. Each step is settled by Erdős–Ko–Rado, Baranyai, a short r | n lemma, a three-set case by hand, or an explicit certificate (a branch-and-bound tree over up-sets in the Gale order with rational dual solutions at the leaves). Section 4 of the paper proves that an accepted certificate implies the step.

## Contents and scope

- [Paper source](paper/ruckle.tex), [bibliography](paper/refs.bib) and [ten-page PDF](paper/ruckle.pdf).
- [verify/check.py](verify/check.py): the certificate checker the proof relies on (about 100 lines, exact rational arithmetic).
- [verify/verify_all.py](verify/verify_all.py): recomputes every step of the band, classifies it and checks every certificate with check.py. Recorded output: [verify_all_r1_5.log](verify/verify_all_r1_5.log) (ends ALL STEPS VERIFIED) and, for r = 6, [verify_all_r6_partial.log](verify/verify_all_r6_partial.log) up to (18,12), stopped by a one-hour time cap during (19,13); the two (19,13) certificates were then checked one at a time with check.py ([check_19_13_0.log](verify/check_19_13_0.log), [check_19_13_1.log](verify/check_19_13_1.log)).
- [verify/recheck_independent.py](verify/recheck_independent.py): a second checker written separately that shares no code with check.py. It recomputes the steps from the definition of g, builds the Gale order by a different algorithm, walks each tree with an explicit stack and checks all 74 certificates again ([r ≤ 5 log](verify/recheck_r1_5.log), [r = 6 log](verify/recheck_r6.log)). [recheck_controls.py](verify/recheck_controls.py) plants nine kinds of corruption in four certificates; all 36 are rejected ([log](verify/recheck_controls.log)).
- [verify/controls_check.py](verify/controls_check.py): controls for check.py and the search (known-good certificates accepted, corrupted ones rejected, known positives found) ([log](verify/controls_check.log)).
- [verify/certs/](verify/certs): the 74 certificates (`cert_n_k_j.pkl`; cert_12_5_2, an r = 7 step, is used only by the controls) and [certificates.csv](verify/certificates.csv), one row per certificate.
- bb.py, bb3.py, bb4.py, bb5.py, driver5.py: the search that produced the certificates (floating-point LPs via SciPy, duals rounded to rationals). The theorem does not depend on this code.
- Scope: a computer-assisted proof, not a formal one; there is no Lean formalisation. The infinite part rests on published MMS thresholds (Hartke–Stolee) that we did not re-verify.
- Use of AI: the reduction, the certificate format and its soundness proof, the search, the certificates, check.py and the first draft of the paper were produced by PÓLYA, a research agent built by the author on Anthropic's Claude Opus 5.5; its internal referee, also Claude Opus 5.5, reviewed each step. Claude Opus 5.5, in Claude Code, supervised the runs and, before release, re-read the paper, checked the cited sources, recomputed the step tables, wrote recheck_independent.py and its controls, and wrote the proof of the r | n lemma. No other AI tools were used. The author is responsible for the content.

## Reproduce

From this directory, with Python 3.10 or later and NumPy (SciPy as well for controls_check.py). The r ≤ 5 checks take seconds; the two (19,13) certificates take check.py about 81 and 50 minutes and recheck_independent.py about 10 and 5 minutes (Apple M-series, one core each).

```sh
(cd verify && python3 recheck_independent.py certs)    # all r <= 6, ends RECHECK PASSED
(cd verify && python3 recheck_controls.py certs)       # ends CONTROLS PASS
(cd verify && python3 verify_all.py 1 5)               # ends ALL STEPS VERIFIED
(cd verify && python3 verify_all.py 6 6)               # slow; ends ALL STEPS VERIFIED
(cd verify && python3 controls_check.py)               # ends CONTROLS PASS
(cd paper && pdflatex ruckle && bibtex ruckle && pdflatex ruckle && pdflatex ruckle)
```

## Licence

The paper and prose are [CC BY 4.0](../LICENSE-PAPERS). Code is [MIT licensed](../LICENSE-CODE).
