# The Sperner property of ordered set partitions

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Level sizes b! S(8, b) of the ordered partitions of an 8-set, with matchings running toward the largest level"></p>

<p align="center"><b>Every pair of adjacent levels has a matching saturating the smaller one, so no antichain beats the largest level.</b><br><sub>Answers Giovanni Rossi's MathOverflow question <a href="https://mathoverflow.net/q/515645">515645</a>.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Order the ordered set partitions of $`[n]`$ by merging two consecutive blocks (the face poset of the permutohedron). The level $`L_b`$ of partitions into $`b`$ blocks has $`b!\,S(n,b)`$ elements.

**Theorem.** For every $`n\ge 1`$, each pair of consecutive levels admits a matching saturating the smaller level. In particular the largest antichain has size $`\max_b b!\,S(n,b)`$, so the poset is Sperner.

This answers [Giovanni Rossi's question](https://mathoverflow.net/q/515645). The proof splits the pairs of levels into two ranges: a matching saturating the coarse level for $`n\le 2+\tfrac{104}{29}(h-1)`$, and a coupling of the two uniform laws on covers beyond it. See [Rossi](https://arxiv.org/abs/2611.34537) and the earlier [normalized matching theorem](https://isitsolved.com/journal/fb73072104a1.md) for partial results and ingredients used here.

Preprint, 15 December 2026, not peer reviewed; open problem solved (MathOverflow). Zenodo: [doi:10.5281/zenodo.25462385](https://doi.org/10.5281/zenodo.25462385), identical to this folder at the tag `ordered-partitions-sperner-v1` (version 1, [doi:10.5281/zenodo.25251798](https://doi.org/10.5281/zenodo.25251798), holds the same paper and Lean sources). Hexagon: [2612.02557](https://hexagonmath.org/2612.02557).

AI use: OpenAI Codex (GPT-6) developed the proof for the remaining range, reviewed related work, drafted the manuscript and wrote the verification code; the full statement is under Attribution below. The author directed the research and is responsible for the content.

## Contents

- `paper/`: `main.tex` and `main.pdf` (seven pages).
- `lean/`: Lean 4 (v4.34.0, Mathlib pinned in `lake-manifest.json`), one file per step of the proof. `OMA.S_mo_515645.main` (every antichain is at most a largest level), `width` and `matching`; standard axioms only (`axiom-validation.txt`, isolated build `build-validation.log`). 4 statement mutants, each a false claim, all rejected (`mutation-validation.log`). `lean/README.md` lists the results. The finite bounds in `Finite.lean` use `decide +kernel`.
- `verify/check_sperner.py`: a separate check in exact rational arithmetic (standard library only) of the small cases the proof uses and of the full construction at small $`n`$; recorded output `results/check_sperner.txt`. `results/lean.txt` is the original clean build log.

## Reproduce

```
python3 verify/check_sperner.py        # compare with results/check_sperner.txt
cd lean && sh verify.sh                # Lean 4.34.0; downloads the Mathlib cache
lean CheckClaims.lean                  # with LEAN_PATH as set in verify.sh
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf main.tex
```

## Proof guide

1. `Transport` gives a conditional reduction from two shape transport assertions H1 and H2 to the antichain statement. It includes the level count, the Stirling recurrence argument and matching via Hall’s theorem.
2. `Potential`, `Balance`, `Incidence`, `Maximum`, `LocalBounds` and `Positivity` give the linear system, the exchange identity and the first-zero argument.
3. `Runs`, `TwoSides` and `Influence` analyze the two affected neighbouring cuts. `Finite`, `Small`, `Binom`, `OuterCuts`, `Diagonal` and `Parameters` give the estimates. `Central` combines these for every size in the central range.
4. `Scan` and `Blocks` relate cut sets to positive lists. `Weights` and `Degrees` prove the outer estimates. `Plan` constructs a feasible flow in all ranges.
5. `Shape`, `Join` and `Push` transfer this flow to block sizes. `Sperner` proves H1 and H2, accounting for tied levels, and applies the reduction. `Width` proves the additional conclusions.

Compile `paper/main.tex` with pdfLaTeX twice. Run `python3 verify/check_sperner.py` with the Python standard library to reproduce `results/check_sperner.txt`. This separate check uses rational arithmetic. Lean does not require Python.

## Attribution

The author directed the research and takes responsibility for the paper. Earlier project notes supplied the composition reduction and a weighted split argument. OpenAI Codex (GPT-6) developed the proof for the remaining range, including the positivity estimate, reviewed related work, drafted the manuscript and wrote the verification code. The Lean proof adapts the public open-math-agents statement and reduction credited in Section 7.

`lean/Transport.lean` adapts the [open-math-agents statement](https://github.com/lefttosolve2/open-math-agents/pull/27328) credited to @Aryan-Poonacha and the [reduction](https://github.com/lefttosolve2/open-math-agents/pull/43653) credited to @wispiANt and contributors. The modified reduction takes real shape flows as inputs instead of assumptions about a specific electrical correction. `Sperner.lean` proves the public theorem in the same encoding. The upstream material remains under Apache 2.0, included as `lean/LICENSE-OMA`. The original code is MIT licensed (LICENSE-CODE). The paper and original text are CC BY 4.0 (LICENSE-PAPERS).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the original code under the [MIT licence](../LICENSE-CODE); the adapted open-math-agents Lean material under Apache 2.0 ([lean/LICENSE-OMA](lean/LICENSE-OMA)).
