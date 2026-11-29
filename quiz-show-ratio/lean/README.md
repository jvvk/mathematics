# Lean formalisation

Lean 4 with Mathlib (versions pinned in `lean-toolchain` and `lake-manifest.json`). Everything is in
`LeanProofs/QuizShowRatio/Main.lean`; `Report.lean` prints the axioms of each result. Standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`); see `axiom-validation.txt`.

Questions are indexed `0, …, n-1` (the note counts from 1), with `0 < α 0 ≤ … ≤ α (n-1) < 1` (`Hyp`). All quantities
are real numbers and every statement is for general `n`; nothing is checked by computation.

What is formalised is the planar problem. `v M` is defined as the maximum of `M s + u` over the polygon `F`
(the note's Lemma 2 identifies this with the value of the quiz show game; that identification rests on two classical
polymatroid facts, Agnetis–Detti–Pranzo–Sodhi 2009 and Edmonds 1970, and is cited, not formalised). The bound
`vk M` is Theorem 4 of the source written literally: `a i = M α i/(1 - α i)`, `b i = 1`, `k` the least index with
`∑_{i>k} 1/b_i ≤ ∑_{i≤k} 1/a_i`, and `vk = λ_k f`.

| Note | Lean |
|---|---|
| Section 2: `c_i`, `g`, `f`, prefix sums `C_p` | `c`, `g`, `f`, `P` (`P k` is `C_k` in 0-indexed form) |
| Lemma 2: the polygon `F`, `h_S(s,u) = ∑_{i∈S} max(s c_i, u)`, and `v` | `F`, `h`, `obj`, `v`; attained and continuous: `F_compact`, `exists_max`, `v_eq`, `le_v`, `v_lipschitz` |
| Theorem 4 of the source, as printed | `a`, `b`, `KCond`, `kIdx`, `lam`, `vk` |
| Lemma 3: the two supporting inequalities and `Q_k` maximises over `G` | `h_ge`, `h_corner`, `supp_le`, `line_le` |
| Lemma 3: `k` lies in `(L_k, R_k]` | `kIdx_spec` |
| Lemma 3: `v_k = σ_k (M + c_k)`, the largest corner line | `vk_eq_line_kIdx`, `vk_eq_line`, `vk_eq_W`, `line_le_vk` |
| Theorem 4's bound `v ≤ v_k`, in planar form | `v_le_vk` |
| Lemma 4: the one-element marginals of `g` at a tight set | `tight_mem`, `tight_not_mem` |
| Lemma 4: `h_S` moves linearly along `(1, -m)`, and `D_S < 0` at tight sets | `h_eventually`, `D`, `D_nonpos` |
| Lemma 4 (key lemma): every maximiser satisfies `u ≤ c_k s` | `key` |
| Theorem 1: the chord step on one interval | `ratio_le_of_interior` |
| Theorem 1: continuity, the left endpoint, and gluing the intervals | `ratio_continuousOn`, `I`, `mono_I`, `Sk`, `mono_S` |
| Theorem 1 (the conjecture) | `ratio_monotone` |

`scripts/mutants.toml` with `scripts/mutate.py`: eight false variants (the ratio decreasing, the key lemma with the
next ray, the key lemma at the left endpoint, the bound reversed, a strictly negative derivative for every tight set,
odds below the failure probability, every corner beating `Q_k`, an additive `g`); every one fails to compile.
