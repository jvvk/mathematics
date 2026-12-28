# Every digraph has a weak-odd covering with two colours

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Two copies of a digraph with two arcs from a to b and two from c to b. With one colour on each arc, b sees each of two colours twice. When one arc carries both colours, b sees colour 2 three times."></p>

<p align="center"><b>Two colours are enough for every digraph, if an arc may carry both.</b><br><sub>Answers Question 4.2 of Hernández-Cruz, Petruševski and Škrekovski, Ars Math. Contemp. 22 (2022), #P2.05</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Colour the arcs of a digraph so that every vertex has a colour that occurs an odd number of times among its incoming arcs, if
there are any, and an odd number of times among its outgoing arcs, if there are any. Three colours always suffice, and two do
not. In a *covering* an arc may receive more than one colour.

- **Theorem 1.** Every finite digraph has a weak-odd covering with two colours. Loops and parallel arcs are allowed.

This was known for tournaments (Gu, Lei, Lian and Taoqiu, 2023). The proof splits each vertex into an out-half and an in-half,
labels a spanning tree of each component from the leaves to the root, and repairs the root by one exchange. It also gives a
polynomial algorithm. How few arcs need both colours is not treated.

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25692628](https://doi.org/10.5281/zenodo.25692628),
identical to this folder at tag `weak-odd-coverings-v1`. Hexagon: [2612.09454](https://hexagonmath.org/2612.09454). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, with loops and parallel arcs | **formalised in Lean 4 with Mathlib**, standard axioms only |
| The construction in the proof | carried out by a program on 21,030 small digraphs and 180,000 random ones; each covering checked from the definition |
| The example that needs three colours | checked by the same program |
| The polynomial running time | argued in the paper; **not formalised** |

## Contents
- `paper/`: `weakodd.tex` and `weakodd.pdf`.
- `verify/`: `paper_proof.py`, its expected output, and `mutants.toml`, nine planted errors that the program rejects. No proof
  depends on it.
- `lean/`: the formal proof, `WeakOdd.weak_odd_covering`. See `lean/README.md`.

## Reproduce
Requirements: Python 3.9 or later (standard library only) and a LaTeX installation.

```
set -o pipefail
(cd verify && python3 -I paper_proof.py | diff - paper_proof_output.txt)
(cd paper && latexmk -pdf weakodd.tex)
```

The program takes a few seconds; it runs the small cases and 20,000 random digraphs. The longer random runs are
`python3 -I paper_proof.py random SEED 60000` for the seeds 1, 2 and 3. For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
