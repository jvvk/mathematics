# Lean formalisation: Theorem 1, the bijection, identity (2) and formula (1)

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json` (v4.34.0). `CheckClaims.lean` prints each
result below with its type and axioms (only `propext`, `Classical.choice`, `Quot.sound`; see `axiom-validation.txt`).
There are no hypotheses, no `sorry` and no `native_decide`. All three statements hold for every `m, n ≥ 0`.

| Lean name | In the note |
|---|---|
| `KN.bijection m n` | Theorem 1: an explicit equivalence `W(L,n) × W(2L,2n+1) ≃ (W(L,n+1) × W(2L,2n)) ⊕ (Fin L × X(m,n))`, `L = m+n+1`; its inverse is `(KN.bijection m n).symm` |
| `KN.identity` | identity (2): `C(L,n) C(2L,2n+1) = C(L,n+1) C(2L,2n) + L·|X(m,n)|` |
| `KN.kreweras_niederhausen` | formula (1): `|X(m,n)| = (m+n+1)! (2m+2n+1)! / ((m+1)! (2m+1)! (n+1)! (2n+1)!)` |
| `W s k`, `X m n` | words of length `s` with `k` ones; triples of paths, the second and third lying below the first (`PathDefs.lean`) |

How the proof is laid out:

1. `PathDefs` and `Cuts` define the words, the walk around the circle of `2L` positions and its heights. `Rotate`,
   `Heights` and `Reroot` relate rotations to height differences.
2. `ThreePaths`, `FirstCut` and `ScanSource` find the step into the first minimum (Lemma 2, the cycle lemma);
   `Exchange` swaps the two bits there (Proposition 4).
3. `TwoStarts`, `Distance` and `BaseCut` give the two good starts (Lemma 3) and select one; `ScanMin`, `ScanHit`,
   `ScanBase` and `ExchangeCuts` give the inverse.
4. `Bonus`, `Blocks`, `Unpack` and `Pack` read an opposite pair as a marked triple (Proposition 5), with both inverse
   laws. `WordCount` counts words and `Formula` does the factorial simplification.

`PathScan` shows that each map performs a number of scan steps linear in `L`. It counts scan updates only and is not
a machine-runtime theorem. `StanleyExamples.lean` (`lake env lean StanleyExamples.lean`) runs the maps on all 3,166
inputs with `m, n ≤ 2` and checks both branch counts and every round trip; the general proof does not use it.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (5 false variants of the stated results, one change
each, all rejected, with the control passing).

Provenance: written on 16 December 2026 by OpenAI's Codex, which designed the interfaces, composed the equivalences and
the scans, with most proof modules drafted by Claude Sonnet (Anthropic) and corrected by Codex. The build, axiom check
and mutation suite in this folder were rerun by Claude Opus 5.5 before release.
