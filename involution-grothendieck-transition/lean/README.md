# Lean formalisation

Lean v4.36.0 with Mathlib (revision pinned in `lake-manifest.json`). The development is `LeanProofs/InvolutionGrothendieck/`
(204 modules); `LeanProofs/InvolutionGrothendieck/Report.lean` lists the claims checked.

## What is proved

| Paper | Lean |
|---|---|
| Theorem 2.3 (two-sided transition) with Corollary 5.7 (stability) | `IG.theorem_2_3` (`IGTheorem23.lean`) |
| Lemma 3.1, ascent case: $`\mathcal D_d\widehat G_v=-\beta\,\widehat G_v`$ | `IG.IsInvGroth.asc` (`IGAsc.lean`) |
| Theorem 6.2 (base family): the single-arc identities $`\mathcal D_{a+k-1}\cdots\mathcal D_a\bigl(x_a\prod_{a<h\le a+k}x_{a\oplus h}\bigr)=x_a\oplus\cdots\oplus x_{a+k}`$ | `IG.dChainIdN_of` (`IGSimple.lean`) |

`IG.theorem_2_3` is stated for any commutative ring without zero divisors `S`, any `β : S` and any family `G` of
polynomials indexed by involutions (lists `[z(1), …, z(N)]`). Definitions follow Section 2: `ev`, `linv`, `crk`
(the rank matrix $`C_z`$), `tau`, `theta`, `Kminus`/`Kplus` (the sets $`K^\pm`$), `Sy` (the weighted sum $`S_y[T]`$),
`xsP` ($`x_{j\oplus k}`$), `IsD` ($`g=\mathcal D_d f`$, cross-multiplied).

## The hypotheses: cited results, not proved here

| Lean | Statement | Source cited in the paper |
|---|---|---|
| `IsInvGroth β N G` | `G` is the dominant product at every dominant $`z`$, and $`\mathcal D_d G_v=G_{\theta(v)}`$ at every descent | Marberg–Wen, Thms 3.6 and 3.3 (MMY Def. 2.7) |
| `SimpleTransLaw β N G` | $`G_{s_m}=x_1\oplus\cdots\oplus x_m`$ | MMY (2.16) with Fomin–Kirillov |
| `FreeLaw N` | $`\tau_{ij}(y)`$ covers $`y`$ exactly at a free rise | Hamaker–Marberg–Pawlowski, Cor. 3.17 |
| `RankLaws N` | $`\ell_{\rm inv}`$ is monotone in the rank-matrix order, and $`\theta`$ raises it by one at an ascent | Björner–Brenti Thm 2.1.5 with Richardson–Springer and Incitti; Section 3 |

`IsInvGroth` determines `G` (every involution is reached from $`w_0`$ by descents), so the theorem is about the
involution Grothendieck polynomials and nothing else.

## Checks

- `axiom-validation.txt`: `#print axioms` for each claim in `Report.lean`; only `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`.
- `build-validation.log`: isolated build of this folder. `SOURCE-SNAPSHOT.json` records the source commit and a
  SHA-256 hash of every file. The project shares its configuration with the author's other Lean work: the `PaperLib`
  folder (vendored Apache-2.0 modules, see `NOTICE`) and the TauCeti requirement are part of that configuration, and
  nothing here imports them.
- `scripts/mutants.toml` with `scripts/mutate.py`: 9 planted errors in the statements (the factor's sign, $`x_j`$ for
  $`x_{j\oplus k}`$, the factor on the $`K^+`$ side, stability one host size early, three wrong single-arc identities, a wrong
  base case, and $`+\beta`$ in the ascent identity). Each is false for the actual $`\widehat G`$, and all 9 are rejected.
  Run: `cd scripts && python3 mutate.py mutants.toml` (Python 3.11+, about 1 minute after the build). Output of the run
  in the isolated release build: `mutation-validation.log`.
- `scripts/vacuity/`: are the hypotheses satisfiable? `Dump.lean` evaluates the Lean definitions for $`N\le6`$ (the
  combinatorics, and `FreeLaw` and `RankLaws` as Boolean mirrors), writing `dump.txt`. `check.py` (sympy) builds `G`
  independently from the two `IsInvGroth` properties along every descent edge and checks that all paths agree, that the
  dominant formula and `SimpleTransLaw` hold, that `G` satisfies MMY Prop. 2.8 (so it is $`\widehat G`$), that Theorem 2.3
  holds on all 190 admissible cases, and that each mutant above is false on some case. Output in `check.log`.
  Run: `lake env lean scripts/vacuity/Dump.lean > scripts/vacuity/dump.txt` then
  `python3 -I scripts/vacuity/check.py scripts/vacuity/dump.txt 6` (about 1 minute).

## Provenance

Codex (OpenAI) wrote the first version of this development, with the ascent identity and the single-arc identities as
hypotheses. Claude (Anthropic) ported it to Lean v4.36, proved `IsInvGroth.asc`, derived `dChainIdN_of` from the cited
value of $`\widehat G_{s_m}`$ (the chain from the identity to $`s_{k+1}`$, then a shift of variables), and wrote the
mutation suite and the vacuity check.
