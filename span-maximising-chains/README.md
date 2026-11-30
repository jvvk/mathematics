# Which orders maximise the span of a chain?

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/c7403d6bbbc7106e1780d8c34833854afcb0116f/assets/chains.svg" width="760" alt="The chain that reaches farthest"></p>

<p align="center"><b>Every best chain has lengths rising then falling; exactly three orders occur for four segments, and the general count is open.</b><br><sub>Partial progress on an open problem · Shape theorem in Lean</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A planar chain has segments of given distinct lengths, each turning anticlockwise by one of given distinct angles; lengths and angles can be used in any order. Which orders put the end farthest from the start? Arthur Queiroz Moura asked on MathOverflow ([question 442949](https://mathoverflow.net/q/442949)), attributing the problem to Ronaldo Garcia, how many relative orders $`a_{n}`$ can be optimal when the angles total at most `π/2`.

When the angles total less than `π`, every optimal chain has strictly unimodal lengths with the two shortest at the ends, turns that fall and then rise, and its longest segment at the smallest turn (Theorem 1), confirming observations of Claude Chaunier; this gives an $`O(n^{2} \log n 2^{n})`$ algorithm (Theorem 2). Exactly three orders occur for four segments ($`a_{4} = 3`$), and an explicit recursive family shows $`a_{n} \ge b_{n}`$ for every $`n`$, where $`b_{n} = 1, 3, 6, 14, 31, 70, 157, \dots`$ is OEIS A006356 (Theorems 3 and 4); in particular $`a_{7} \ge 31`$, two more than the list in the question. Equality $`a_{n} = b_{n}`$ is conjectured and open.

Preprint v1, 8 October 2026, not peer reviewed. Theorem 1 and $`a_{4} = 3`$ are formally verified in Lean 4 (`lean/`, standard axioms only). The realisation theorem has a hand proof; it and every numerical claim are checked by exact programs, two of them written independently. The author used AI tools (Codex, OpenAI; Claude, Anthropic) in this work, as described in the paper's acknowledgement, and is responsible for its content.

## Contents

- `paper/`: `paper.tex` and `paper.pdf`.
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0; `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, `scripts/mutants.py` runs the mutation tests.
- `verify/`: exact certificates (lengths integer, turns `2 arctan(t/d)`).
  - `verify.py` (with `certificate.py`, `solver.py`, `sweep.py`, `constructive.py`): checks all 124 witnesses for n = 4..8, the Table 1 and Table 2 examples, the exact sweep against unrestricted enumeration (`--audit`), both n = 7 orders against all 1,814,400 classes (`--exhaustive-n7`), and the 290 constructed optima (`--recursive`).
  - `recheck/recheck.py`: an independent recheck sharing no code with the programs above (standard library only); `--fast` skips the two 1.8-million-class enumerations.
  - `explore/`: the linear-programming exclusion test and numerical searches behind Section 7. Exploratory, not proofs.

## Reproduce

```
cd verify
python3 recheck/recheck.py --fast      # about 20 seconds; drop --fast for the full n = 7 enumerations
python3 verify.py                      # default checks; add --audit --exhaustive-n7 --recursive for the rest
cd ../paper && latexmk -pdf paper.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
