# Lean formalisation: the whole note

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json`. The sources are in `LeanProofs/Slit236/`;
`CheckClaims.lean` prints each result named in `Report.lean` and its axioms (only `propext`, `Classical.choice`,
`Quot.sound`; see `axiom-validation.txt`). No result is taken as a hypothesis: Shapiro's identity, cited in the note, is proved here from the Catalan recursion.

| Lean names | In the note |
|---|---|
| `unsort_sort`, `exists_unique_canon`, `exists_sorted`, `sorted_unique` | Lemma 3, cycle sorting and its inverse |
| `lemma4i`, `lemma4ii`, `coeff_rec`, `factorial_WK`, `factorial_WK2` | Lemma 4, parts (i) and (ii), the counting formula |
| `cycle_lemma`, `stop_free`, `stop_balanced`, `lemma5_dyck`, `lemma5_bridge`, `balanced_stop`, `return_count_step`, `free_stop` | Lemma 5, return counts by the cycle lemma and stopping times |
| `mark_count`, `pair_split`, `lemma6`, `cs_one` | Lemma 6, the cyclic weight of bilateral atoms (marking argument and pair splitting) |
| `cyc_BA`, `onSlit_flat`, `onBarred_flat`, `card_pos_rot`, `cor7` | Figure 1 and Corollary 7, `T_m = C_m` for odd `m` (236(b)) |
| `rec_conv`, `card_DP`, `prop8`, `recolour_sum`, `flip_weight` | Proposition 8 and its recolouring involution |
| `lemma9`, `P_odd` | Lemma 9 |
| `closing`, `shapiro`, `a01`, `endpoint01` | Section 5, 236(a): `a_{0,1}(2n+1) = 4^n C_n` |
| `aB00`, `pos_two`, `a11`, `am11`, `binom_236d`, `endpoint11` | Section 6, 236(c), (d), (e) |
| `cd_even`, `card_deco`, `cycle_weight_237d`, `count_237d`, `b2i0`, `bB00` | Section 7, 237(d) and 237(e) |
| `b11_plus_bm11`, `diagonal_sum`, `diag_237b` | Section 7, `b_{1,1} + b_{−1,1} = 2·4^n C_n`, reducing 237(b) to 237(a) |

Route differences, all inessential and recorded in the note's verification paragraph: the formal proofs detach the
first piece or primitive loop where the text detaches the last, and they use Lemma 4(i) in its recursive form
`N W(N) = Σ_{m=1}^{N} m c(m,0) W(N−m)` (marking a unit of size) rather than through the factor `1/q!`.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suites (run from `scripts/`): `python3 mutate.py mutants.toml`, and the same for `mutants2.toml` to
`mutants5.toml`: 85 false variants of the stated results (12, 14, 21, 17 and 21), one change each; all rejected, with every control passing; about twelve minutes in all. The transcript of that run in this layout is `scripts/mutation-log.txt`.
