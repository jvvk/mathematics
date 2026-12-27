# Proofs of four conjectural series of Zhi-Wei Sun for 1/π

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="680" alt="The plane of u = 4xt and v = 4t, with Sun's four points (2) to (5), the three rational curves joining them to the origin along which the generating function is modular, and the curve x²t = 1 used by Cooper, Wan and Zudilin for the eight series they proved."></p>

<p align="center"><b>Sun's four open series for 1/π involving F<sub>n</sub>(x) are proved: the proof works not at fixed x, where the generating function satisfies an equation of order four, but along rational curves in the (u, v) plane through his points.</b><br><sub>MathOverflow 369569 · computer-assisted proof, certified by exact computation · see the note on Y. Park's Lean proofs</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`F_n(x)=\sum_{k=0}^{n}\binom nk\binom{n+2k}{2k}\binom{2k}k x^{n-k}`$. Zhi-Wei Sun conjectured the four series

```math
\begin{aligned}
\sum_{n\ge0}\frac{6n+1}{(-1728)^n}\binom{2n}nF_n(-324)&=\frac{24}{25\pi}\sqrt{375+120\sqrt{10}},\\
\sum_{n\ge0}\frac{4n+1}{(-160)^n}\binom{2n}nF_n(-20)&=\frac{\sqrt{30}}{5\pi}\cdot\frac{5+c^{1/3}}{c^{1/6}},\qquad c=145+30\sqrt6,\\
\sum_{n\ge0}\frac{357n+103}{2160^n}\binom{2n}nF_n(-324)&=\frac{90}{\pi},\\
\sum_{n\ge0}\frac{n}{3645^n}\binom{2n}nF_n(486)&=\frac{10}{3\pi},
\end{aligned}
```

the third in June 2011 and the fourth in January 2012 (Conjecture 4.4 of *Some new series for 1/π and related congruences*, Nanjing Univ. J. Math. Biquarterly 31, 2014) and the first two in 2020 ([MathOverflow 369569](https://mathoverflow.net/q/369569), August 2020; Conjecture 5.1 of Colloq. Math. 173, 2023). Cooper, Wan and Zudilin proved the other eight of Sun's 2011 series with $`F_n(x)`$, and van Hoeij, Tsai and Ye ([arXiv:2410.19289](https://arxiv.org/abs/2410.19289), §4) listed these four as open in 2024. This paper proves all four. Yerem Park had earlier given a Lean proof of the third series by the same route ([Zenodo, 5 December 2026](https://doi.org/10.5281/zenodo.24869158)), and after this paper's first version gave Lean proofs of the other three ([Zenodo, 17 December 2026](https://doi.org/10.5281/zenodo.25322627)); the introduction of the paper describes how the works relate.

For fixed $`x`$ the generating function $`\sum_n\binom{2n}nF_n(x)t^n`$ satisfies a differential equation of order four, and a computer search finds none of order three, so the proof does not work at fixed $`x`$. Writing the sum as a value of a function $`G(u,v)`$ with $`u=4xt`$, $`v=4t`$, there is a rational curve through each of Sun's points, starting at the origin, along which $`G`$ satisfies a symmetric square of order three; an eta quotient of level 30 (or 10 for the second series) parametrises it. Sun's points become complex multiplication points fixed by Atkin–Lehner and related involutions, and modular equations of degrees 2, 5 and 7 give the constants. One further identity converts Sun's weight $`n`$, a derivative at fixed $`x`$, into the derivative along the curve.

Parts of the modular side were known: Almkvist ([arXiv:1211.6563](https://arxiv.org/abs/1211.6563), Example 21) lists the level-30 operator that appears on the curve for the last two series, with a conjectured formula at the point of the fourth, and the Schwarzian equations of levels 30 and 10 are tabulated by Jorgenson, Smajlović and Then (J. Number Theory 204, 2019) and by El Basraoui and McKay (LMS J. Comput. Math. 20, 2017). The curves through Sun's points and the identity that converts his weight are not in that literature; for the third series they appear in Park's earlier work.

Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 13 December 2026); not peer reviewed. Version 2 cites Y. Park's Lean proofs and says how the works relate. Version 3 corrects the attribution of Sun's series (5.7), whose printed form omits a factor binom(2n,n), and withdraws the remark that the three further series are open, since Park has proved them; the four identities and their proofs are unchanged. Zenodo: [doi:10.5281/zenodo.25671436](https://doi.org/10.5281/zenodo.25671436), identical to this folder at tag `sun-series-one-over-pi-v3` (v2: [doi:10.5281/zenodo.25488894](https://doi.org/10.5281/zenodo.25488894); v1: [doi:10.5281/zenodo.25140661](https://doi.org/10.5281/zenodo.25140661)). Hexagon: [hexagon:2612.02555v2](https://hexagonmath.org/abs/2612.02555v2). No part of the paper is formalised in Lean: it is a computer-assisted proof in which every finite identity (differential equations, Schwarzian identities with valence bounds, modular equations to past their polar bounds, the values at the special points) is certified by exact computation, and a second set of programs sharing no code with the first rechecks them, partly exactly and partly to finite order or numerically (Section 7 of the paper says which). The proof was found by Codex (OpenAI); the literature search, the separate recheck and the paper were done with Claude (Anthropic), as described in the paper's section on AI tools. The author is responsible for the content.

## Contents

- `paper/`: `sun-series-one-over-pi.tex` and `.pdf`, `curves.pdf` (Figure 1) and `make_figure.py`, which draws it.
- `verify/`: the certificate programs (`certificate.py`, `modular.gp` with its output `modular.out`), the separate recheck (`recheck.py`, `recheck_modular.gp`), their recorded outputs, the mutation suites, exploratory checks and the original proof report. `verify/README.md` maps each file to the result it supports.

## Reproduce

Requirements: Python 3.11 or later (the mutation runner uses `tomllib`) with SymPy, mpmath and NumPy; PARI/GP (tested with 2.19); matplotlib for the figure.

```
cd verify
python3 certificate.py            # about 2 minutes; ends "All four checks passed."
sh run_gp.sh modular.gp           # reproduces modular.out exactly; last line GP_SCRIPT_COMPLETE
python3 recheck.py                # about 30 seconds; ends "ALL CHECKS PASSED"
sh run_gp.sh recheck_modular.gp   # prints "ALL MODULAR CHECKS PASSED", then GP_SCRIPT_COMPLETE
cd ../paper && python3 make_figure.py && latexmk -pdf sun-series-one-over-pi.tex
```

`run_gp.sh` runs a GP file and fails unless GP reaches the script's last line without printing an error (GP itself exits 0 after `error()`).

Mutation tests (each suite plants wrong constants or wrong curve data and requires every run to fail with that mutant's own expected diagnostic; results in `verify/mutation-results.txt`), in `verify/`: `python3 mutate.py mutants_certificate.toml`, `python3 mutate.py mutants_modular.toml` and `python3 mutate.py mutants_recheck.toml`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
