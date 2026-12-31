# Minimal winning trees for Connect Four have maximum degree at most four

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The tree K(1,2)(2;2,2): a centre x with two leaves x1, x2 and two neighbours y1, y2, each carrying two leaves. Alice's first two stones, x and y2, are highlighted."></p>

<p align="center"><b>If Alice wins Connect Four on a tree and on no proper subtree, every vertex has degree at most four. So a tree of maximum degree five or more on which Alice wins is never minimal.</b><br><sub>Conjecture 5.1 of Beeler and Keaton, Art Discrete Appl. Math. 9 (2026) #P3.05.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In Connect Four on a graph, Alice and Bob alternately claim vertices, Alice first, and the first to own the four
vertices of a path wins. Beeler and Keaton call a graph on which Alice wins minimal if she wins on no proper subgraph.
All minimal trees on which Alice wins in exactly four moves have maximum degree four, and they conjectured that a tree of
maximum degree five on which Alice wins is never minimal (Conjecture 5.1).

- **Corollary 1 (the conjecture).** If Alice wins on a finite tree T and on no proper subtree of T, every vertex of T
  has degree at most four. Hence a tree with a vertex of degree five or more on which Alice wins has a proper subgraph
  on which she wins.
- **Theorem 1.** Let U be a subtree none of whose proper subtrees is a Maker-Breaker win for Alice. Then for any stones
  given to Alice in advance, a Maker-Breaker win on U is a win in the ordinary game.
- **Theorem 2.** A subtree is a minimal win of the ordinary game exactly when it is a minimal Maker-Breaker win.
- **Theorem 3.** In a minimal Maker-Breaker winning subtree every vertex has at most four neighbours.

In the Maker-Breaker game Bob only blocks, so his own paths do not count. Theorem 1 says that on a tree this is the
only win Alice needs. Alice starts at the lowest vertex whose subtree wins with that vertex given; Bob then has few
useful replies, and against each one Alice either forks at once or splits the board into a part she wins by induction
and parts where Bob cannot even win the Maker-Breaker game. Theorem 3 then follows from a spare-vertex argument:
around a vertex of degree five, one branch can be dropped without losing the win.

Preprint v1, 31 December 2026; not peer reviewed. Archived at Zenodo,
[doi:10.5281/zenodo.25849072](https://doi.org/10.5281/zenodo.25849072) (tag `connect-four-minimal-trees-v1`); Hexagon
[2612.13562](https://hexagonmath.org/2612.13562). The
author used AI tools in this work: OpenAI's Codex (gpt-6.3-astra) found the proof; Anthropic's Claude (Opus 5.5)
checked it by hand, formalised it in Lean and drafted the text, as described in the paper's acknowledgement. The
author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Corollary 1, Theorems 1-3, Lemmas 1-2 | proved in Lean 4 with Mathlib, no `sorry`, axioms propext, Classical.choice, Quot.sound only (`lean/axiom-validation.txt`) |
| The Lean statements can fail | 10 planted false variants (degree at most three, a single spare vertex, two coinciding arms, the induction without its minimality hypothesis, ...), all rejected (`lean/scripts/`) |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `lean/`: the Lean sources (`LeanProofs/ConnectFourTrees/`), `CheckClaims.lean`, the build and axiom records, and the
  mutation suite. See `lean/README.md` for the map from the paper to Lean names.

## Reproduce

Lean 4.36.0 (elan) and network access for the Mathlib cache.

```
cd lean
lake exe cache get
lake build LeanProofs                 # compiles the proofs
lake env lean CheckClaims.lean        # statements and axioms of the headline results
cd scripts && python3 mutate.py mutants.toml   # optional, about 15 minutes: each false variant must fail
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
