# Lean formalisation: the bijection on binary trees

Lean 4 with Mathlib, pinned by `lean-toolchain` and `lake-manifest.json`. The sources are in
`LeanProofs/InternalTriangles/`; `CheckClaims.lean` prints each result below and its axioms (only `propext`,
`Classical.choice`, `Quot.sound`; see `axiom-validation.txt`).

The formalisation works with binary trees. A triangulation of the `(n+2)`-gon is a binary tree with `n` nodes, and its
internal triangles are the non-root nodes with two children; this classical correspondence (Stanley, *Catalan
Numbers*, Theorem 1.5.1, recalled in Remark 3 of Section 6 of the paper) is taken as given, and the paper's Section 2
lemmas, which read a triangulation as a Dyck word in polygon language, are not formalised.

| Lean name | In the paper |
|---|---|
| `undyck_dyck`, `dyck_undyck` | Corollary 6: a tree and its Dyck word determine each other |
| `parseBridge_bridge`, `bridge_parseBridge` | Lemma 7: a bridge factors uniquely into excursions |
| `enc_dec` | Lemma 8 in its first-passage form: a word with `k` more letters `D` than `U` factors uniquely |
| `card_marked` | Theorem 10: marked right children with two children number `C(2n−3, n−4)`, by a bijection onto words |
| `card_internal` | Theorem 1: `t(n) = 2·C(2n−3, n−4)` for `n ≥ 4`, by mirror symmetry |

Route difference: the formal map is a mirror variant of the paper's `Φ`. It uses Lemma 8 in its first-passage form, so
its word is `dyck(T1) D dyck(L1) D dyck(L2) D dyck(R1) D dyck(R2) D B` (the five Dyck words before the bridge `B`)
rather than the paper's `B D E_1 ⋯ D E_5`. Both maps are bijections onto the same words and prove the same count.

Build: `lake exe cache get && lake build && lake env lean CheckClaims.lean`.
Mutation suite: `cd scripts && python3 mutate.py mutants.toml` (9 false variants of the stated results, one change each; all rejected, with every control passing; transcript in `scripts/mutation-log.txt`).
