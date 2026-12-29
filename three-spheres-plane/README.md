# Three spheres and a plane: a probability of one half

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three unit circles centred at A, B, C on a line, a random point on each, the triangle through the three points, and dashed lines showing the right angle at the middle point."></p>

<p align="center"><b>A random point on each of three unit spheres centred at (−1,0,0), (0,0,0), (1,0,0):<br>their plane meets the segment AC with probability exactly 1/2, also given the middle point.</b><br><sub>Answers <a href="https://math.stackexchange.com/q/5097561">Mathematics Stack Exchange 5097561</a> · proof by one measure-preserving reflection · checked in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Unit spheres are centred at $`A=(-1,0,0)`$, $`B=(0,0,0)`$ and $`C=(1,0,0)`$, and a uniform random point is chosen on each. Dan asked on [Mathematics Stack Exchange 5097561](https://math.stackexchange.com/q/5097561) (September 2025) for the probability that the plane through the three points meets the segment $`AC`$. A simulation gave $`0.50009`$; the one answer's symmetry argument was shown by a commenter not to prove it.

**Theorem.** If $`a,c`$ are independent with laws invariant under every orthogonal map and $`|b|=1`$, the plane through $`A+a`$, $`b`$, $`C+c`$ meets the open segment $`AC`$ with the same probability as it misses the closed segment. For uniform points on the spheres the probability asked for is exactly $`\tfrac12`$, also conditionally on the middle point.

- Since $`|b|=1`$, the middle point sees $`AC`$ at a right angle (Thales): $`\alpha=A-b`$ and $`\gamma=C-b`$ are orthogonal.
- With $`R`$ the reflection in the plane perpendicular to $`\alpha`$, the map $`(a,c)\mapsto(-Ra,Rc)`$ preserves the law and changes the sign of $`h(\alpha)h(\gamma)`$, where $`h(w)=\det(X,Y,w)`$ is the plane's equation. So it swaps "crosses" with "misses".
- The same map sends the crossing point $`t`$ of the line $`AC`$ to $`1/t`$, which proves the claim of the original answer.

Preprint v1, 29 December 2026, not peer reviewed. The answer settles the question as asked. The equality of the two probabilities for each middle point is proved in Lean; the null-set step for uniform laws is proved in the note only. The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found the involution and the proof; Anthropic's Claude (Opus 5.5) checked the proof independently, wrote the Lean proof and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` (3 pages), and `make_visual.py`, which draws `visual.svg`.
- `verify/`:
  - `check_exact.py`: exact rational check of the determinant identities on 567 configurations of rational points on the spheres: the map is an involution, preserves the spheres, flips $`h(\alpha)`$ and fixes $`h(\gamma)`$, and inverts $`t`$ (log `check_exact.txt`). `mutants.toml` plants 3 errors, all rejected (`mutants.log`).
  - `simulate.py`: simulation of the original problem and of fixed middle points, with a control off the sphere with diameter $`AC`$ that must differ from $`\tfrac12`$ (log `simulate.txt`).
- `lean/`: the Lean proof; see `lean/README.md`.

## Reproduce

```
cd verify && python3 check_exact.py && python3 simulate.py && python3 mutate.py mutants.toml
cd ../lean && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
