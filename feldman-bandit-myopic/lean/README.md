# Lean proof: myopic play is optimal in Feldman's bandit with any number of arms

**Wins and losses** (`LeanProofs/FeldmanBandit/Main.lean`, `Policy.lean`). `FeldmanBandit.myopic_optimal`: for a finite set of arms, 0 ≤ a, b ≤ 1,
nonnegative prior weights, any horizon n and any nondecreasing φ, a myopic strategy has at least the expected utility φ(number of wins) of
every other strategy. `FeldmanBandit.nouiehed_ross` is the case P(at least k wins). A strategy is an arbitrary function of the past;
probabilities are explicit sums over the 2ⁿ result sequences. `exists_myopic` shows that a myopic strategy exists.

**General payoffs** (`General.lean`, `GeneralPolicy.lean`). `FeldmanBandit.General.myopic_optimal_iff`: let F₁ and F₂ be probability measures on
ℝ and φ a bounded measurable function, with at least two arms. Playing an arm most likely to be special is optimal for all horizons, priors
and initial fortunes u, among measurable strategies, if and only if ∫ φ(u + x) dF₂ ≤ ∫ φ(u + x) dF₁ for all u. `General.myopic_optimal` is the
sufficiency for both orders of the arms (c = 1: most likely special first; c = −1: least likely first).

In the general part `expect` is an iterated integral over the payoffs, and `posterior` uses the densities (Radon-Nikodym derivatives) of F₁ and
F₂ with respect to F₁ + F₂. `Myopic` is required after every past, including pasts of probability zero.

## Paper to Lean

| Paper | Wins and losses | General payoffs |
|---|---|---|
| V, A and the regret, equation (1) | `value`, `act`, `regret` | `value`, `act` |
| "worse for j", "agree down to j" | `Worse`, `Agree` | `General.Worse`, `General.Agree` |
| Proposition 3, (R1) to (R3) | `Good`, `good` | `General.Good`, `General.good` |
| Lemma 4, equation (4) | `act_sub_act` | `General.act_sub_act` |
| Lemma 5 | `good_of_gain` | `General.good_of_gain` |
| One play | `act_zero`, `good_zero` | `General.act_zero` |
| Section 4, the three verifications | `good_succ` | `General.Good.step` |
| Theorem 1, Corollary 2, Theorem 6 | `myopic_optimal`, `nouiehed_ross` | `General.myopic_optimal`, `General.myopic_optimal_iff` |

**Not** formalised: that a measurable myopic strategy exists for every prior in the general case, strategies with extra randomness, and the remark that φ can be arbitrary if there are finitely many payoffs.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # axioms: propext, Classical.choice, Quot.sound
```

`scripts/mutants.toml` and `scripts/mutants-general.toml` plant 12 and 10 false variants; all are rejected and the untouched files pass
(output in `mutation-run.txt` and `mutation-run-general.txt`):
`cd scripts && python3 mutate.py mutants.toml && python3 mutate.py mutants-general.toml` (Python 3.11 or later). `PaperLib/` is vendored by the
source project and is not used by this proof.
