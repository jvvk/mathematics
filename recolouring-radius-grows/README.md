# An extra colour can increase the radius of the recolouring graph

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Two height profiles on a path of 20 vertices: a straight line rising from 0 to 19, and a zigzag band, one example of the narrow profile the path must reach before either extra vertex can be recoloured."></p>

<p align="center"><b>A path on 20 vertices plus two vertices, one joined to each parity class, has rad C<sub>3</sub> ≤ 33 and rad C<sub>4</sub> ≥ 38. Joined to a clique, such graphs make rad C<sub>k+1</sub>/rad C<sub>k</sub> and diam C<sub>k+1</sub>/diam C<sub>k</sub> unbounded for every fixed k ≥ 3.</b><br><sub>Questions 15 and 14 of Cambie, Cames van Batenburg and Cranston, Electron. J. Combin. 33(1) (2026) P1.18 (Questions 17 and 16 of arXiv 2412.19695v1).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The k-recolouring graph C<sub>k</sub>(G) has the proper k-colourings of G as vertices, two being adjacent when they
differ at one vertex. Cambie, Cames van Batenburg and Cranston found a 10-vertex graph whose recolouring diameter goes
up from 15 to 17 when a fourth colour is allowed, while its radius goes down. They asked whether the radius is necessarily
nonincreasing when a colour is added (Question 15) and whether the diameter ratio can be unbounded for fixed k
(Question 14).

Let H<sub>m</sub> be the path v<sub>0</sub>…v<sub>2m−1</sub> with two nonadjacent vertices a and b, a joined to the
odd and b to the even path vertices, and let G<sub>m,k</sub> be H<sub>m</sub> joined to a clique on k − 3 vertices.
The graph H<sub>m</sub> is due to Dave Goel ([Hexagon 2611.00260v1](https://hexagonmath.org/2611.00260v1), Section 4.1,
10 November 2026; on Zenodo from 30 October 2026), who proved by the same height argument that diam C<sub>4</sub>(H<sub>m</sub>) is quadratic in m. New
here: the linear three-colour bound, a lower bound valid from every colouring (needed for the radius), and the answers
to both questions.

- **Theorem 1.** C<sub>3</sub>(H<sub>m</sub>) and C<sub>4</sub>(H<sub>m</sub>) are connected, rad C<sub>3</sub>(H<sub>m</sub>) ≤ 3(m + 1)
  and rad C<sub>4</sub>(H<sub>m</sub>) ≥ C(m − 1, 2) + 2. At m = 10: 33 < 38, so Question 15 has answer no.
- **Theorem 2.** For every k ≥ 3, rad C<sub>k</sub>(G<sub>m,k</sub>) ≤ (2k + 1)(m + 1) and
  rad C<sub>k+1</sub>(G<sub>m,k</sub>) ≥ C(m − 1, 2) + 2, both graphs connected. So Question 15 has answer no for every
  k, and Question 14 has answer yes.

Both theorems are proved by hand. With three colours the two sides of H<sub>m</sub> can be recoloured wholesale. With
four, start with a and b sharing a colour and the path coloured 0, 1, 2, 0, 1, 2, …; a height function on the path
shows that about m²/2 moves are needed before a or b can move at all, whatever colouring is the target.

Preprint v1, 31 December 2026; not peer reviewed. Archived at Zenodo,
[doi:10.5281/zenodo.25831894](https://doi.org/10.5281/zenodo.25831894) (tag `recolouring-radius-grows-v1`); Hexagon
[2612.13264](https://hexagonmath.org/2612.13264) (screening). The author used AI tools in this work: OpenAI's Codex
(gpt-6.3-astra) found the graphs and the proofs of both theorems (Goel's earlier use of H<sub>m</sub> surfaced in a
Codex referee report before release); Anthropic's Claude (Opus 5.5) checked the proofs, wrote
the independent computations and drafted the text, as described in the paper's acknowledgement. The author is
responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1 and 2 | proved by hand in the paper; every step re-derived by a second reader |
| Lemma 3 at m = 10 (rad C<sub>3</sub>(H<sub>10</sub>) ≤ 33) and connectivity of C<sub>3</sub>(H<sub>10</sub>) | `verify/independent/claude_check.py`: breadth-first search from T over all 106,272 proper 3-colourings (count by a separate transfer computation); eccentricity 33 |
| The height count is tight at its first stage | the same script: the first moment a or b can move is exactly C(m − 1, 2) path moves after the periodic start, m = 2, …, 10 |
| The same facts, from separate code | `verify/codex/check22.py` (breadth-first search on H<sub>10</sub>: eccentricity of T and the 36-move escape) and `escape.py` (exact count by dynamic programming for m = 1, …, 16, 20, 32, 64, matched by breadth-first search for m ≤ 8) |
| The check can fail | 5 planted errors, all rejected (`verify/mutants/`) |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/independent/`: Claude's check and its output (`claude_check.txt`).
- `verify/codex/`: Codex's two scripts and their outputs (`.txt`). One line was added to each for the release, so that
  it refuses to run under `python -O`, which would skip its assertions.
- `verify/mutants/`: the mutation runner, the suite and its run.

## Reproduce

Python 3.9 or later, standard library only (3.11 or later for the mutation runner).

```
cd verify/independent && python3 -I claude_check.py      # ends "rad C_3(H_10) <= 33 < 38 <= rad C_4(H_10)"; seconds
cd ../codex && python3 -I check22.py && python3 -I escape.py
cd .. && python3 -I mutants/mutate.py mutants/independent.toml
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
