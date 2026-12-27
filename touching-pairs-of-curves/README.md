# Curves that pairwise meet exactly once can have superlinearly many touching pairs

<!-- visual:start -->
<p align="center"><b>Pach conjectured that n curves, every two meeting exactly once, have O(n) touching pairs. False: for every d there are 2^d such curves whose touching graph is the hypercube Q_d, so ½ n log₂ n pairs touch.</b><br><sub>Pach's conjecture (in print since 2015) · grounded families, every curve touches log₂ n others · at least ¼ n log₂ n for every n · grounded families: at most K n log n, so the order is n log n there · all families: best upper bound O(n^(3/2)) (Ackerman–Keszegh 2026), true order open</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A family of Jordan arcs in the plane is *precisely 1-intersecting* if every two arcs have exactly one common
point, where they either cross or touch, and no point lies on three arcs. Pach conjectured that n such arcs have
O(n) touching pairs (stated in Györgyi, Hujter and Kisfaludi-Bak, Comput. Geom. 2018, and in Ackerman and Keszegh,
European J. Combin. 2024 and arXiv:2603.11885). It was known for x-monotone arcs and, when no arc ends on another, for
arcs whose endpoints lie in boundedly many faces; the best general bound was O(n^(3/2)).

- **Counterexample (new).** For every d ≥ 2 there are 2^d arcs, labelled by binary strings of length d, all
  starting on a common circle and otherwise outside it, such that two arcs touch exactly when their labels differ
  in one position and every other pair crosses. The touching graph is Q_d, so T = ½ n log₂ n with n = 2^d, and
  every arc touches log₂ n others.
- **Every n.** The first n labels give families with T = Σ_{k<n} s(k) ≥ ¼ n log₂ n touching pairs (s(k) the binary
  digit sum of k; the edge count of an initial segment of the cube is classical, Hart 1976).
- **Matching upper bound for grounded families (new in v2).** If all arcs start at distinct points of one closed
  Jordan curve and stay on one side of it, then T ≤ K n log₂ n for an absolute constant K. So the maximum over
  grounded families is Θ(n log n). The constant from the proof is enormous. Halving the ground follows
  Ackerman and Keszegh; the linear bound between the halves is new. The proof uses their bound O(n^(3/2)) once, and a finite search on at most six arcs.
- **Method.** The arcs are given by explicit rules on binary strings: a type for each pair (cross or touch, and
  how), and the order in which each arc meets the others, from a 17-entry table with three exceptions written as
  regular expressions. Realisability is a genus-zero condition on a rotation system; it suffices to check every
  four arcs at a time (the genus-0 case of a theorem of Colin de Verdière, Medina, Roldán-Pensado and Salazar,
  Discrete Comput. Geom. 2020, reproved here with the mod-2 intersection form); and reading four labels column by
  column with finite automata settles all four-arc configurations of every length at once by a finite closure.

Preprint v2, 27 December 2026 (v1: 26 December 2026); not peer reviewed. Zenodo: [doi:10.5281/zenodo.25671451](https://doi.org/10.5281/zenodo.25671451), the folder at tag `touching-pairs-of-curves-v2` (version 1: [doi:10.5281/zenodo.25654054](https://doi.org/10.5281/zenodo.25654054)). Hexagon: [2612.08337](https://hexagonmath.org/abs/2612.08337). Version 2 adds Theorem 2 and Section 6; the other results are unchanged. Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 2.2 (face count), Lemma 2.3 (four labels suffice), Section 5 (diagram to curves), Corollary 1.2, Lemma 6.2 and Theorem 2 | proofs on paper |
| Proposition 4.1 (every four labels pass, every length) | two closure programs sharing no code: `verify/certificate.py` (445 states, 366 with four distinct strings) and `verify/closure.py` (533 states, 448), the same 246 four-label diagrams; every comparison transitive, every diagram with 7 faces |
| The full diagram D_d is spherical with touching graph Q_d, d = 2 to 8 | `verify/full_diagrams.py` (builds D_d from the rules and traces its faces) |
| Every four-label restriction of D_d, d ≤ 6, is a diagram of the closure (635,376 sets for d = 6) | `verify/restrictions.py` |
| Three labels at a time do not suffice (remark after Lemma 2.3) | `verify/three_labels.py` |
| Tables 1 and 2 as printed (read from `paper/touching.tex`) equal the rules of the three programs (Table 1 entry by entry; for the certificate, the hand-written automata are proved equivalent to the printed regular expressions by a product construction); Table 3, the worked example, Example 3.1; the count and bound of Corollary 1.2 (checked for d ≤ 6 and n ≤ 20,000; proved on paper for all n) | `verify/paper_claims.py` |
| The rules are not slack: each of the 119 single-entry changes of Table 1 and each deletion of an exception fails | `verify/controls.py` |
| Lemma 6.1 (the 16 words of Table 4 cannot occur) | two searches sharing no code: `verify/forbidden_paths.py` (face counts) and `verify/forbidden_paths_faces.py` (drawing through faces); `verify/upper_claims.py` reads Table 4 from `paper/touching.tex`, runs both and requires equal counts after every arc, ending at 0 |
| Planted errors in the checks | 23 mutants, each rejected by a failed assertion (`verify/mutants.toml`, `verify/mutation-run.log`) |

Not formalised in Lean. There are two exhaustive steps, each done by two programs that share no code: the closure of
Proposition 4.1 (445 or 533 states) and the search on at most six arcs of Lemma 6.1. The topological steps (rotation
systems and surfaces, the intersection form) are proved on paper. A second model checked every proof step and
re-ran the closure independently. Figure 1 shows the order and type of the meetings for d = 2; it is a drawing, not
a certified realisation (Theorem 1 provides one).

## Contents

- `paper/`: `touching.tex`, `fig_d2_paths.tex` (the curves of Figure 1) and `touching.pdf`.
- `verify/`: the checks above (Python 3.10 or later, standard library only; under a minute in all; every mathematical
  checker refuses to run under `python -O`), `mutate.py` and `mutants.toml` (Python 3.11 or later).

## Reproduce

```
cd paper && latexmk -pdf touching.tex
cd ../verify
python3 -I certificate.py a.json            # 445 states, 246 diagrams, all pass
python3 -I closure.py b.json                # 533 states, 246 diagrams, 0 failures
cmp a.json b.json                           # the two closures give the same diagrams
python3 -I full_diagrams.py                 # d = 2..8: genus 0, touching graph Q_d
python3 -I restrictions.py                  # d = 2..6: every four-label restriction is in the closure
python3 -I three_labels.py                  # 1296 order systems, 9 locally spherical, 4 not spherical
python3 -I paper_claims.py
python3 -I controls.py                      # 122 altered rule sets, all rejected
python3 -I upper_claims.py                  # Table 4: 16 words impossible, two programs agree
python3 -I mutate.py mutants.toml           # optional, about twenty seconds; 23 mutants rejected
```

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository.
