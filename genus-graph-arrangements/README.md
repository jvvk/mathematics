# A sharp genus bound for pairwise intersecting graph arrangements

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three bundles of four parallel arcs crossing pairwise once, each closed at one end by a genus-one piece"></p>

<p align="center"><b>If a graph with fixed rotations has genus at least h and is covered by pairwise intersecting connected pieces, some 4h of the pieces already have genus at least h.</b><br><sub>Sharp even for arcs that cross pairwise exactly once.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Fix a rotation system on a finite graph $`G`$ and write $`\gamma`$ for the least genus of a closed orientable surface carrying an embedding with these rotations. Cover $`G`$ by a finite family of nonempty connected subgraphs, any two of which share a vertex.

**Theorem.** For every $`h\ge 1`$, if $`\gamma(G)\ge h`$ then the union of some at most $`4h`$ members has $`\gamma\ge h`$. Equivalently, embeddability in genus $`g`$ is decided by the subfamilies of at most $`4g+4`$ members. The bound is sharp for every $`h`$, even when the members are paths, each two meet in exactly one vertex where their four half-edges alternate, and no three meet.

Colin de Verdière, Medina, Roldán-Pensado and Salazar ([DCG 2020](https://doi.org/10.1007/s00454-019-00126-6)) proved the sharp bound $`4g+5`$ when one distinguished member meets all the others, and $`4g+4`$ for arrangements of pseudocircles, answering Ortner's question. Here no distinguished member is needed and the bound is $`4g+4`$. The proof localizes alternating forms on the cycle space: in characteristic other than two, an alternating $`k`$-form that vanishes on every $`2k`$-member subfamily vanishes, and $`2k+1`$ is the exact bound in characteristic two. One consequence: prescribed signed thrackle data are realizable on the sphere exactly when every restriction to four edges is.

Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 15 December 2026), not peer reviewed; independent human review is pending. Version 3 updates only the paper's date and archive references. Zenodo: [doi:10.5281/zenodo.25671442](https://doi.org/10.5281/zenodo.25671442), identical to this folder at the tag `genus-graph-arrangements-v3` (version 2, [doi:10.5281/zenodo.25484296](https://doi.org/10.5281/zenodo.25484296), is the tag `genus-graph-arrangements-v2`; version 1.1, [doi:10.5281/zenodo.25462663](https://doi.org/10.5281/zenodo.25462663), is the tag `genus-graph-arrangements-v1`; version 1, [doi:10.5281/zenodo.25254278](https://doi.org/10.5281/zenodo.25254278), holds the same paper, Lean sources and checks). Hexagon: [2612.02564](https://hexagonmath.org/2612.02564).

Version 2 adds one remark to the introduction: Ortner asked whether subarrangements of size $`4+g`$ suffice in genus $`g`$, the first arXiv version of Colin de Verdière et al. recorded this as open, and the tightness of $`4g+4`$ answers it in the negative for every $`g\ge1`$. Theorems, proofs, Lean sources and checks are unchanged.

AI use: at the author's direction, OpenAI Codex developed the proofs and the sharpness construction, wrote the verification programs and the Lean formalisation, and drafted the manuscript. The author is responsible for the content.

## Contents

- `paper/`: `locality.tex` and `locality.pdf` (five pages), with the figure `bundles.pdf` and its generator `bundles.py` (ReportLab).
- `lean/`: Lean 4 (v4.36.0, Mathlib v4.36.0 = `fc4f59e577`), one file per step; `lean/README.md` maps the argument to the files. In the finite rotation model: `Genus.Rotation.test_iff` (genus $`g`$ is decided by subfamilies of at most $`4g+4`$ members), `Genus.sharp_test` and `Genus.optimal` ($`4g+4`$ is optimal for every $`g`$), `Genus.Handle.tight`, and `Genus.Rotation.twice` (rank of the skew pairing is twice the genus). In signed crossing words: `Ribbon.sharp_completion` and `Ribbon.completion_count` (the single-crossing construction). Standard axioms only (`axiom-validation.txt`, `verified.txt`); every module is compiled with warnings as errors and then replayed in a fresh kernel environment (`build-validation.log`). 7 statement mutants, each a false claim, all rejected (`mutation-validation.log`). Outside Lean: the translation between the two encodings, their reading as embeddings in topological surfaces, and the general alternating $`k`$-form theorem over varying fields.
- `verify/locality.py` (with `independent.py`, standard library only): the boundary-walk counts of the four-arc piece and its deletions, and the single-deletion drop for genus 1 to 8. `verify/genus_solver.py` (z3-solver 5.1.0): the characteristic-two example on $`K_4`$ and the face counts of the piece. Recorded outputs in `verify/results/`. Lean uses neither script.

## Reproduce

```
python3 -B verify/locality.py          # compare with verify/results/locality.txt
python3 -B verify/genus_solver.py      # needs z3-solver; compare with verify/results/genus_solver.txt
cd lean && sh recheck.sh /absolute/path/to/.lake/packages      # a built mathlib v4.36.0
cd scripts && GENUS_PACKAGES=/absolute/path/to/.lake/packages python3 mutate.py mutants.toml
cd ../../paper && pdflatex locality.tex && pdflatex locality.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code and Lean sources under the [MIT licence](../LICENSE-CODE).
