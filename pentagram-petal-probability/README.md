# The random pentagram petal probability is not one half

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A pentagram on five points of a circle with three consecutive triangular petals a, b, c shaded, and the certified bounds 0.49994616 < P(a² < bc) < 0.49994635."></p>

<p align="center"><b>Five uniform random points on a circle, joined as a pentagram: for three consecutive petals a, b, c,<br>0.49994616 &lt; P(a² &lt; bc) &lt; 0.49994635, so the probability is not 1/2.</b><br><sub>Answers <a href="https://mathoverflow.net/q/470132">MathOverflow 470132</a> and <a href="https://math.stackexchange.com/q/4901216">Mathematics Stack Exchange 4901216</a> · computer-assisted proof · algebra checked in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Five points are chosen independently and uniformly on a circle and joined by the five chords that skip one point. Dan asked on [Mathematics Stack Exchange 4901216](https://math.stackexchange.com/q/4901216) and [MathOverflow 470132](https://mathoverflow.net/q/470132) (April 2024) whether $`P(a^2<bc)=\tfrac12`$ when $`a,b,c`$ are the areas of three consecutive petals. Simulations of $`10^7`$ trials agreed with $`\tfrac12`$; r.e.s. ran $`1.4\times10^{11}`$ trials and reported $`0.499947\pm0.000004`$, which is evidence but not proof.

**Theorem.** $`0.49994616 < P(a^2<bc) < 0.49994635`$. In particular the probability is less than $`\tfrac12`$.

- With half-gaps $`a,\dots,e`$ (in turns) and $`s(x)=\sin\pi x`$, the ratio of petal areas factors as $`A_0^2/(A_1A_2)=D^2q^3(q+C)`$ with $`q=s(e)/s(b)`$, by Ptolemy's identity.
- On each slice where $`b+e`$ is fixed, $`q`$ increases, so the event is an initial interval of the slice. Its length is an explicit angle, and the probability becomes a triple integral of that angle.
- The integral is enclosed by trapezoidal rules after a logistic change of variables, with analytic error bounds from strips of holomorphy, evaluated in interval arithmetic with outward rounding. The coarse grid already gives $`p<0.49994764<\tfrac12`$.

Preprint v1, 29 December 2026, not peer reviewed. The answer settles the question as asked. The area formula, the factorisation, the slice structure and the root enclosure used by the program are proved in Lean; the density reduction, the analytic error bounds and the interval sum are not. The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found the factorisation, the analytic error bounds and the certificate program; Anthropic's Claude (Opus 5.5) derived the area formula used here, checked the reduction and the certificate with independent programs, wrote the Lean proofs and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` (4 pages), and `make_visual.py`, which draws `visual.svg`.
- `verify/`:
  - `certify.cpp`: the certificate (interval arithmetic, outward rounding); `result22.txt` and `result26.txt` are its outputs for the grids $`L=22`$ and $`L=26`$. `PROOF.md` writes out every analytic estimate.
  - `check_claim.py`: checks that the two outputs prove the bounds stated in the note (sum minus and plus the error bounds, hex and decimal endpoints). `mutants.toml` plants 4 false claims, all rejected (`mutants.log`).
  - `crosscheck.py`: rational checks of the constants used in `PROOF.md`.
  - `reduction_check.py` and `quad_check.py`: independent checks sharing no code with the certificate. The first compares the slice length with brute-force Cartesian petal areas and runs a Monte Carlo; the second evaluates the triple integral by tanh-sinh quadrature in stick-breaking coordinates (0.49994629).
- `lean/`: the Lean proofs; see `lean/README.md`.

## Reproduce

```
cd verify && python3 check_claim.py && python3 mutate.py mutants.toml   # seconds
bash run_all.sh   # rebuilds the certificate, reruns both grids (L = 26 is the long one) and every check
cd ../lean && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
