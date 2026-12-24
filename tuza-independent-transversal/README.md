# Tuza's conjecture for graphs with an independent set meeting every triangle

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: two square hubs s1 and s2 over a path x1 x2 x3 x4; s1 is joined to x1, x2, x3 and s2 to x2, x3, x4; two edge-disjoint triangles s1x1x2 (blue) and s2x3x4 (red) are shaded. Right: the path alone with lists {1}, {1,2}, {1,2}, {2} above its vertices; the edge x1x2 has colour 1, the edge x3x4 colour 2, and the middle edge is uncoloured"></p>

<p align="center"><b>If a graph has an independent set S meeting every triangle and every vertex outside S has at most four neighbours in S, then τ(G) ≤ 2ν(G). In particular Tuza's conjecture holds whenever |S| ≤ 4.</b><br><sub>Tuza (1984): the edges meeting all triangles can be chosen at most twice as numerous as a largest family of edge-disjoint triangles.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Tuza conjectured that every graph $`G`$ satisfies $`\tau(G)\le2\nu(G)`$, where $`\nu(G)`$ is the largest number of edge-disjoint triangles and $`\tau(G)`$ the fewest edges meeting every triangle. The conjecture is open; the best general constant is below $`2.8`$.

This paper studies graphs with an independent set $`S`$ that meets every triangle. Then $`H=G-S`$ is triangle-free, every triangle is a vertex of $`S`$ over an edge of $`H`$, and packing and covering triangles become a list edge-colouring problem on $`H`$: the list of a vertex $`x`$ is $`L_x=N(x)\cap S`$ (figure above). The class contains every tripartite graph and every join of an independent set with a triangle-free graph (Puleo 2017 proved the conjecture for joins). Here the neighbourhoods of the vertices of $`S`$ may differ. Colouring the edges of $`H`$ red shows that $`\tau\le\tfrac83\nu`$ in this class follows from recent work of Yi and of Wang on families with one red edge per triangle.

The results:

- **Theorem 1.1.** If every vertex $`x\notin S`$ has $`|L_x|\le4`$, or at most three neighbours $`y`$ in $`H`$ with $`|L_x\cap L_y|\ge2`$, then $`\tau(G)\le2\nu(G)`$. In particular the conjecture holds when $`|S|\le4`$, with no restriction on the triangle-free graph $`H`$, on degrees or on density. The proof combines recolouring fans with a parity argument on a conflict graph.
- **Theorem 1.4.** A topological criterion: the conjecture holds when no neighbourhood graph $`H[N(s)]`$ contains a connected edge-critical subgraph of minimum degree at least $`3`$ with odd vertex cover number. It rests on a connectivity bound for matching complexes and a deficiency form of the topological Hall theorem. All triangle-free graphs on at most $`12`$ vertices qualify.
- **Theorem 4.8.** A refinement with reserved triangles, which handles the triangle-free circulant on $`\mathbb Z_{13}`$ with connection set $`\{\pm1,\pm5\}`$ (Greenwood and Gleason's graph), where the homological lemma fails.
- **Theorem 1.5.** A peeling rule: the conjecture holds when the neighbourhood graphs overlap along a forest, and a combination theorem joins the three methods.

The full literature comparison, including the classical results on $`\alpha`$-critical graphs and the deficiency Hall theorem that the proofs use, is in the paper.

Preprint v1, 13 December 2026, not peer reviewed; folder version 2, 17 December 2026. Zenodo: version 2 [doi:10.5281/zenodo.25337911](https://doi.org/10.5281/zenodo.25337911), identical to this folder at the tag `tuza-independent-transversal-v2`; all versions [doi:10.5281/zenodo.25158025](https://doi.org/10.5281/zenodo.25158025) (v1: [doi:10.5281/zenodo.25158026](https://doi.org/10.5281/zenodo.25158026), tag `tuza-independent-transversal-v1`). Hexagon: [2612.03499](https://hexagonmath.org/2612.03499).

Version 2 adds a Lean formalisation of Theorem 1.1 and Corollary 1.2 (`lean/`). The paper is unchanged.

AI use: the new results and their proofs were first found by OpenAI's Codex in two sessions, from a statement of the problem by the author. Codex also refereed a draft and found prior work now cited. Claude Opus 5.5 (Anthropic) searched the literature, re-derived every proof, wrote the independent verification programs and drafted the paper. The Lean formalisation was written by Codex, with most proof modules drafted by Claude Sonnet (Anthropic); Claude Opus 5.5 rebuilt it and wrote its mutation suite. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `tuza.tex` and `tuza.pdf`.
- `verify/`: Python 3.11 or later with OR-Tools (`ortools`) and NetworkX, and `nauty` (`geng`) for `crit.py`. Every program exits nonzero on any discrepancy. No proof of a theorem, proposition or lemma depends on these programs; they are independent checks of the finite case of order 11, of the numbers stated for the circulant, and of the constructions in the proofs (paper, Section 6).

| Program | Checks (paper section) | Origin | Runtime |
|---|---|---|---|
| `certify11.py` | order 11 case of Prop. 4.7 without Surányi (standard library only); asserts counts 2812 / 28215 / 3945 / critical 0 | Codex | ~1 s |
| `crit.py` | independent check for orders 6..11 on the `geng` output (2,294 graphs); exits 1 on empty input or any edge-critical graph of defect ≤ 3 | Claude | ~1 s |
| `homology.py` (needs `check.py`), `verify13.py`, `mod3.py` | the circulant Z: matching counts and reduced F2 Betti numbers in dimensions 0..4; boundary ranks 844, 1261, 351; ranks over F3 | Codex | < 1 s |
| `z13.py` | independent recomputation, all asserted: counts, Betti numbers 0,0,0,1,52,0, reduced Euler characteristic 51, c = 9, c(Z−e) = 8, c(Z−u−v) = 7 | Claude | < 1 s |
| `sharp.py` | the example after Cor. 4.9: c values 8 and 6, reduced Betti numbers 0,0,1,14,0 (asserted) | Claude | < 1 s |
| `local4b.py` | the Section 3 construction, with the assertions listed in Section 6 (fans not reconstructed; best T exhaustive only when \|V_B\| ≤ 18); up to 40 maximum packings with maximum \|D\| per instance; asserts solver status | Claude | ~2 s per seed |
| `climb.py` | hill-climb towards large conflict graphs B, same assertions; `status` exits 1 on any failure (`--mutate` drops the tie-break, so failures are then expected) | Claude | ~10 s per climb |
| `keyx_witness.py` + `keyx_witnesses.json` | the three tie-break-free packings violating the key exchange: each is validated as a packing, must fail with exactly 'key exchange' and have smaller \|D\|; the tie-broken packings must pass | Claude | < 1 s |
| `odd_stress.py` | odd cycles of B of lengths 5, 7, 9; exhaustive T for 5 and 7 | Claude | ~1 min |
| `leaf.py` | the lift construction of Lemmas 5.1 and 5.2 (`leaf` or `equal`, then seed and count), plus τ ≤ 2ν | Claude | ~10 s per 1000 |
| `leaf_mutants.py` | two planted errors in the lift must each be rejected by 'lifted cover invalid' (a timeout or crash counts as a harness failure); the original must pass | Claude | ~10 s |
| `circ.py` | exact (ν, τ) for the circulant with r full layers and one layer missing a vertex (not stated in the paper) | Claude | < 1 s |

- `results/`: logs of the runs quoted in Section 6. `climb1.jsonl` and `climb2.jsonl` are the search (450,909 packings, 9,189 with edges in B, no failure); `mut1.jsonl` is the run with the tie-break dropped, whose three failures are the stored witnesses. Read any of them with `python3 verify/climb.py status <file>`.

- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: Theorem 1.1 and Corollary 1.2 with no extra hypotheses, standard axioms only; 4 false variants of the two statements, all rejected. `lean/README.md` maps the Lean names to the paper. Theorems 1.4, 1.5 and 4.8 are not formalised.

## Reproduce

```
cd verify
python3 certify11.py && python3 z13.py && python3 sharp.py
python3 homology.py && python3 verify13.py && python3 mod3.py
for n in 6 7 8 9 10 11; do geng -c -t -d3 -q $n; done | python3 crit.py
python3 keyx_witness.py && python3 odd_stress.py && python3 leaf_mutants.py
python3 local4b.py run /tmp/l4.jsonl 0 3 && python3 local4b.py status /tmp/l4.jsonl
python3 leaf.py leaf 0 1000 && python3 leaf.py equal 0 1000
python3 climb.py status ../results/climb1.jsonl && python3 climb.py status ../results/climb2.jsonl
python3 climb.py run /tmp/c1.jsonl 0 40 && python3 climb.py status /tmp/c1.jsonl    # optional, about 15 minutes
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd ../paper && latexmk -pdf tuza.tex
```

The first five lines take about two minutes in all. The `climb.py run` line regenerates `climb1.jsonl` (seeds 0 to 39); `climb2.jsonl` is seeds 100 to 139 and `mut1.jsonl` is seeds 0 to 19 with `--mutate`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
