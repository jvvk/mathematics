# Lean proof of Slater's Conjecture 17

`SlaterSeq.slater_conjecture_17` states: for every finite set S of positive integers there are a finite vertex set and a
connected graph on it that is k-sequential, for k ≥ 1, exactly when k ∈ S. The definitions are at the top of
`LeanProofs/SlaterSeq/Basic.lean` (`size`, `IsSequential`, `MainStatement`).

The bound |V| + |E| ≤ C·T⁵⁰ of Theorem 1.2 is **not** formalised. In the Lean proof S is fixed and N = 200·q²⁰ with q large.

## Paper to Lean

| Paper | Lean |
|---|---|
| Section 2, S = ∅ | `main_empty` |
| Section 2, withheld slots and pendant edges | `place_bijective`, `off_hiP` in `Layout.lean` |
| Lemma 2.1 | `Vals.hub_paths`, `fix_inj`, `Vals.U_nonpos` |
| Section 2, every k ∈ S occurs | `Frame.positive` |
| Lemma 3.1 | `exists_even4` (the random set), `Choice.good` (the counting facts, structure `Good`) |
| Lemma 3.2 | the fields `few` and `fewH` of `Good` |
| Lemma 3.3 | `conn_random` |
| Lemma 4.1 | `swap_lemma` |
| Lemma 4.2 | `large_error` |
| Proposition 4.3 | `affine_of_few_gap` (Steps 1 to 5), `near_affine` |
| Section 5 | `devs_few`, `shape_random` |
| Lemma 6.1 | `small_random` |
| Section 6, end of the proof | `exists_outcome`, `Frame.restrict`, `value_mem` |

## Where it departs from the paper

- **No reservoirs.** Each base whose path runs upwards is coupled with one whose path runs downwards and uses the same hubs.
  For every k the two paths need one pendant edge at each of the four hubs of a segment, so the numbers of pendant edges do
  not depend on k. The parity conditions of the paper disappear too. The extra bases are lengths of further edges inside Y.
- The hubs are A = K, A′ = 2K, B = (2i+4)K and B′ = (2i+3)K + s(i+1) − s(i), with i counted from 0.
- One random set in a long interval serves for X and Y. Only X is thinned.
- The first and last 2q¹⁶ integers of [N, 2N − 1] are put into Y, which makes the short rows non-empty at once.

`LeanProofs/GracefulSpectrum/` holds three files from the formalisation of the companion result on graceful spectra. They
contain the general lemmas behind Steps 1 to 5 of Proposition 4.3.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` plants 23 false variants, one or more for each stage of the proof; all are rejected and all untouched
files pass: `cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later, about half an hour).
