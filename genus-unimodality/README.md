# Unimodal genus distributions for products of cubic outerplanar graphs and for planar graphs of bounded degree

<!-- visual:start -->
<p align="center"><b>Mohar conjectured that every genus distribution is unimodal. Three cases proved: every product of the Chen–Yang tree polynomials of diameter at most four; every forest with expected matching deficit at most 1/2 or above an absolute constant (so all but an exponentially small proportion of 2-connected cubic outerplanar graphs); and large simple planar graphs of bounded degree, 2-connected and 3-edge-connected, with small cuts, including bounded treewidth.</b><br><sub>Mohar, JCTB 2026, Conjecture 10 · Gross's question for cubic outerplanar graphs (2011) · log-concavity fails here (Chen–Yang 2026), unimodality survives · a coefficient test whose finite products are unimodal · the general conjecture stays open</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A rotation system of a connected graph G fixes a cyclic order of the edge-ends at each vertex and so a cellular
embedding of G in an orientable surface; g_k(G) counts the rotation systems of genus k. Gross, Robbins and Tucker
conjectured (1989) that (g_k) is always log-concave. Mohar disproved this and conjectured that (g_k) is always
unimodal (J. Combin. Theory Ser. B 178 (2026), Conjecture 10). Gross asked the question for cubic outerplanar graphs
(J. Graph Algorithms Appl. 2011, Research Problem 1). Chen and Yang (arXiv:2612.07021) reduced that case to the
matching number of a uniformly random edge subset of a tree T, with generating polynomial Z_T, found trees for
which Z_T is not log-concave, and restated the conjecture as open.

- **Products of trees (Theorem 1).** A coefficient test whose finite products are always unimodal: if u_j = (j+1+h)a_(j+1)/a_j
  rises by at most one per step, every product of such polynomials is unimodal, though the product need not pass
  the test itself (Lemma 8; ultra-log-concavity is the
  case h = 0 with u_j nonincreasing). Every tree of diameter at most four passes after reversal, so every finite
  product of their Z_T is unimodal; this covers all the Chen–Yang examples and their products, and log-concavity
  there can fail only where consecutive coefficients grow by a factor at least 13. Also covered: an edge with at
  most 100 star branches (exact certificate), and trees with private leaves under a weight condition.
- **Forests (Theorem 2, Corollary 3).** Z_H is unimodal for every forest H whose expected matching deficit D is at
  most 1/2, or at least an absolute constant D_0, with no restriction on degrees or diameter. Hence Z_T is unimodal
  for every large tree of bounded degree, at most exp(O(n log log n / log n)) trees on n vertices are exceptions,
  and all but a proportion exp(−Ω(N)) of 2-connected cubic outerplanar multigraphs on N vertices have unimodal
  genus distributions. The range 1/2 < D < D_0 stays open, and D_0 is not evaluated.
- **Planar graphs (Theorem 4).** For simple planar graphs of bounded degree that are 2-vertex-connected and
  3-edge-connected, the genus distribution has no secondary peak more than O(√n) from its mean; it is unimodal for
  all large n when o(√n) edges cut the graph into pieces of size o(n), in particular for bounded treewidth.
- **Method.** Exponential tilting moves each cut to the median of a tilted law; explicit injections handle the
  tails, a separator decomposition writes the tilted law as a mixture of fair binomials, and a local limit argument
  gives strict log-concavity near the mean.

Preprint v1, 26 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25671179](https://doi.org/10.5281/zenodo.25671179), the folder at tag `genus-unimodality-v1`. Hexagon: [2612.08772](https://hexagonmath.org/2612.08772). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Lemma 8 (product lemma), Lemmas 10, 12 to 25, Theorems 1(a), 1(c), 2, 4 and Corollary 3 | proofs on paper, each key step checked independently by a second model |
| Proposition 11 (a central edge with at most 100 star branches: Theorem 1(b)) | two certificates sharing no code, exact integers: `verify/certificate.py` (2,343,926 groups, 5,882,578 coefficients of (3), all nonnegative) and `verify/bivariate_certificate.py` (bivariate generating polynomials keeping both orientations, 13,794,378 evaluations, none negative) |
| The branch formula of Section 4.3 | `verify/branch_formula.py`: against direct enumeration of edge subsets on 227 small trees |
| Lemma 8 on small sequences; the identity and test of Lemma 10; the bound of Section 4.2 and class (c) | `verify/paper_checks.py`: all 17,391 pairs and 19,600 triples of small sequences passing the test give unimodal products; the identity for AC − B² (sympy); law (5) against direct matching counts on 373 rooted trees of depth at most two (281 of diameter exactly four) and a weighted grid; Section 4.2 on 914 trees |
| Lemma 8 at random | `verify/product_stress.py`: 20,000 random products of two to five factors passing the test, exact rationals |
| The rank formula rank B = 2X of Section 7 | `verify/rank_formula.py`: X from the facial walks against the rank over F_2 of B on a cycle-space basis, at all 55,440 rotations of K4, the prism, the cube, the octahedron, W5 and W6 |
| Planted errors in these checks | 11 mutants, each rejected (`verify/mutants.toml`, `verify/mutation-run.log`) |
| Section 8 of the paper (evidence, not used in any proof) | `verify/evidence/`: Z_T for all trees to 16 vertices and products of Chen–Yang trees; all 141,082 rooted trees of orders 2 to 15; the facial-walk genus at every rotation of 57 small planar graphs (54,338,960 rotations) and the local thresholds of Section 7 at every rotation of 12 of those graphs plus the cube (154,128 rotations, 1,794,576 thresholds); heuristic annealing searches for a counterexample (646,546 mutation proposals, exact coefficients with floating-point scoring, none found) and the location of every log-concavity failure (`anneal/failures.py`) |

Not formalised in Lean. The proofs are analytic and probabilistic (tilting, local limit theorems, separator
decompositions) beyond what can be formalised in reasonable time; the one exhaustive step, Proposition 11, is the
pair of certificates above.

## Contents

- `paper/`: `genus.tex` and `genus.pdf`.
- `verify/`: the checks above (Python 3.10 or later; `paper_checks.py` needs networkx and sympy), `mutate.py` and
  `mutants.toml` (Python 3.11 or later). Every checker in `verify/` exits nonzero on failure and refuses to run
  under `python -O`.
- `verify/evidence/`: the exploratory programs behind Section 8, with their recorded outputs (`*.out`, `*.jsonl`);
  `planar/local.py` needs networkx and NumPy 2.0 or later, `planar/darts.cpp` a C++17 compiler. These programs
  are exploratory: their results are checked by comparing output with the recorded files, not by exit status.

## Reproduce

```
cd paper && latexmk -pdf genus.tex
cd ../verify
python3 -I -B certificate.py                # about a minute; PASS: Proposition 11 certificate, s <= 100
python3 -I -B bivariate_certificate.py      # about 15 seconds; PASS: independent certificate
python3 -I -B branch_formula.py             # 227 passed
python3 -I -B paper_checks.py               # a few seconds; PASS
python3 -I -B product_stress.py             # a few seconds; PASS
python3 -I -B rank_formula.py               # about 25 seconds; PASS: 55440 rotations
python3 -I mutate.py mutants.toml           # optional, about six minutes; 11 mutants rejected
cd evidence/planar                          # optional: Section 8, planar graphs, under a minute
python3 -B graphs.py > graphs.in && c++ -O3 -std=c++17 darts.cpp -o darts && ./darts < graphs.in > darts.out
python3 -B summary.py | diff - summary.out && python3 -B local.py | diff - local.out
```

The other evidence programs are rerun as `python3 -B exhaustive.py 16` and `python3 -B products.py`
(`trees-and-products/`), `python3 -B trees.py` (`rooted-trees/`), `python3 -B failures.py | diff - failures.out`, and `bash run_anneal.sh`, `bash run_anneal2.sh`
(`anneal/`, time-limited searches that rewrite the `.jsonl` logs; a failing child is not reported by the shell
scripts' exit status).

## Licence

The paper is released under CC BY 4.0 and the code under the MIT licence; the texts are `LICENSE-PAPERS` and `LICENSE-CODE` at the root of the jvvk/mathematics repository.
