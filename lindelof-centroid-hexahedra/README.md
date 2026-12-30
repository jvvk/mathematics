# Which hexahedra touch their insphere at the centroids of their faces?

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="700" alt="Schlegel diagrams of the two hexahedral types Lindelöf left open. Left: a pentagon v1 to v5 with inner vertices a and b, two quadrilaterals and three triangles, and a dashed mirror line through a, b and v4. Right: two pentagons sharing the edge L1 L2, the two ends shaded, and the middle edge Q+ Q- drawn bold."></p>

<p align="center"><b>The cube, the regular pentagonal pyramid of height four times the inradius and the regular triangular bipyramid with trirectangular apices are the only hexahedra whose insphere touches every face at its centroid.</b><br><sub>Answers Lindelöf's question 113 (L'Intermédiaire des Mathématiciens, 1894), left open for two types in his memoir of 1899</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Lindelöf showed in 1869 that a polyhedron of largest volume for its surface area, among those with a given number of
faces, circumscribes a sphere that touches every face at its centroid. In 1894 he asked which hexahedra have this
property. His memoir of 1899 settled five of the seven combinatorial types of hexahedra and left two open: two
pentagons, two quadrilaterals and two triangles (3²4²5²), and one pentagon, two quadrilaterals and three triangles
(3³4²5). Schoen conjectured in 1986 that the first has no such realisation.

- **Theorem 2.** No convex hexahedron of type 3³4²5 is centroid-tangent. A forced mirror symmetry reduces the question
  to four polynomial equations; an exact elimination leaves one real solution in the admissible domain, at which two
  vertices coincide.
- **Theorem 3.** No convex hexahedron of type 3²4²5² is centroid-tangent. The proof is a computer-assisted interval
  certificate in five unknowns, with a local uniqueness argument at two degenerate limits.
- **Theorem 1.** Together with Lindelöf's five cases, the three classical solids above are the only centroid-tangent
  hexahedra.

Preprint v1, 30 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25807050](https://doi.org/10.5281/zenodo.25807050). Hexagon: [2612.12571](https://hexagonmath.org/2612.12571).
Prepared with AI assistance: both proofs were found by OpenAI's Codex; Anthropic's Claude re-derived every equation,
checked them with independent code, audited the certificate, wrote the Lean formalisation of the elimination and the
text, and searched the literature; a Codex referee report and a fix check were answered before release. See the
paper's note on the use of AI.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Proposition 5 (the elimination for type 3³4²5) | **formalised in Lean 4 with Mathlib** (`typeD_degenerate`); 6 false variants fail to compile |
| The four conditions of Section 3.3 | `verify/independent/check_d_equations.py`: a direct construction, 40-digit arithmetic, sharing no code with the elimination |
| Lemma 4 (forced symmetry) | proved in the paper; checked by hand, not formalised |
| Proposition 6, global part (type 3²4²5²) | `verify/certificate/cert.cpp`: outward-rounded interval arithmetic and Taylor models, 625 boxes left, all near the two degenerate points |
| Proposition 6, local part | `verify/certificate/local.py`: interval Jacobian and projected Hessian, exact centres |
| The one-end formulas of Section 4.2 | `verify/independent/check_c_end.py`: a direct construction, 50-digit arithmetic, 83 samples |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/certificate/`: Codex's proof notes (`PROOF.md`), the exact elimination `verify_d.py` (SymPy), the interval
  certificate `cert.cpp`, `tree.h`, `affine.h`, `build.sh`, the local argument `local.py`, the driver `verify.sh`,
  and the recorded outputs (`*.out`; `verified.out` is the certificate run). `explore.py` and `search_c.py` are the
  exploratory searches that preceded the proof.
- `verify/independent/`: the two independent checks with their outputs, and the notes of the cross-checks between
  the two models (`route1-claude-check.md`, with a note on what it superseded; `d-symmetry-*.md`).
- `verify/lean-certificate/`: the scripts that compute the certificates in the Lean file (`chain.py`: pseudo-division
  and Bezout identity; `tail.py`: the last steps; `sos.py`: the sum-of-squares certificate for f12, needs cvxpy) and
  `gen_lean.py`, which writes `HexD.lean` from their cached outputs (`*.pkl`). The pickles are our own outputs;
  regenerate them with the three scripts rather than load pickles from elsewhere.
- `lean/`: the formalisation. See `lean/README.md`.

## Reproduce

Requirements: Python 3.11 or later with SymPy and mpmath, a C++17 compiler that honours IEEE-754 binary64 (no
fast-math, no contraction), Lean via `elan`, and a LaTeX installation.

```
cd verify/certificate && sh verify.sh | diff - verified.out    # about a minute
cd ../independent
python3 -I check_d_equations.py | diff - check_d_equations.out  # a few minutes
python3 -I check_c_end.py | diff - check_c_end.out              # a few minutes
cd ../../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml                    # 6 of 6 rejected
cd ../../paper && latexmk -pdf note.tex
```

Codex's scripts check with `assert`: run them without Python's `-O`. The two independent checks exit non-zero if a
check fails.

## Licence

Paper: CC BY 4.0. Code: MIT. See the repository root.
