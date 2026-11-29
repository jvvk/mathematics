import Mathlib

/-!
# A counterexample to Brethouwer–Fokkink Conjecture 14 (search and rescue on a poset)

Brethouwer and Fokkink (arXiv:2312.06622v2, Conjecture 14; Brethouwer's thesis, Conjecture 7.14) conjectured:
in the OSR game with a completely reducible distribution and all Bayesian factors `≥ 1`, an optimal Searcher strategy
contains (plays with positive probability) a pure strategy that is backjumping.

The counterexample has five locations `0,1,2,3,4` on the tree `(0,((1,2),(3,4)))` and success probabilities
`Pr(S) = (9/10)^[0∈S] · t^[S meets {1,2,3,4}] · a(|S∩{1,2}|) · b(|S∩{3,4}|)` with `t = 101/100`,
`a = (1, 3/5, 6/25)`, `b = (1, 3/8, 3/32)`.

What is proved (all in exact rational arithmetic):
* `pr_eq_sum`, `μ_nonneg`, `μ_sum`: `Pr` comes from a genuine distribution `μ` of the five success indicators,
  given explicitly (a Bernoulli(9/10) location `0`, and two pair laws scaled on the block `{1,2,3,4}`).
* `completelyReducible`: every set of two or more locations splits into co-independent parts (Definitions 8, 9).
* `top_split_unique`, `block_split_unique`: the only co-independent splits are the tree's, so the tree is forced.
* `factor_12`, `factor_34`, `factor_block`: the Bayesian factors of Theorem 11 are `3/2, 3/2, 101/100`, all `≥ 1`.
* `q_guarantees`, `guarantee_le`: the value of the game is `V = 57946023/306400000`.
* `optimal_no_backjump`: every optimal Searcher strategy gives probability zero to every backjumping order.

The finite checks (`decide +kernel`) verify explicit witnesses from the note: the distribution, the two optimal
strategies and the payoff table of its appendix. The game-theoretic step (`optimal_no_backjump`) is proved in general.
-/

namespace BackjumpingCounterexample

open Finset

/-- The five locations. -/
abbrev Loc := Fin 5

/-- The block of four locations below the root. -/
def blk : Finset Loc := {1, 2, 3, 4}

/-- The factor on the block node. -/
def t : ℚ := 101 / 100

/-- Success probability factor of the pair `{1,2}` given how many of `1, 2` are visited. -/
def fa : ℕ → ℚ
  | 0 => 1
  | 1 => 3 / 5
  | _ => 6 / 25

/-- Success probability factor of the pair `{3,4}`. -/
def fb : ℕ → ℚ
  | 0 => 1
  | 1 => 3 / 8
  | _ => 3 / 32

/-- `Pr(S)`: the probability that every visit in `S` succeeds. -/
def pr (S : Finset Loc) : ℚ :=
  (if (0 : Loc) ∈ S then 9 / 10 else 1) * (if (S ∩ blk).Nonempty then t else 1) *
    fa (S ∩ {1, 2}).card * fb (S ∩ {3, 4}).card

/-! ## A genuine distribution -/

/-- The law of `(β₁, β₂)` at `t = 1`: patterns `00, 10, 01, 11` have probabilities `1, 9, 9, 6` over `25`. -/
def lawA (T : Finset Loc) : ℚ :=
  if (1 : Loc) ∈ T then (if (2 : Loc) ∈ T then 6 / 25 else 9 / 25)
  else (if (2 : Loc) ∈ T then 9 / 25 else 1 / 25)

/-- The law of `(β₃, β₄)` at `t = 1`: `11, 9, 9, 3` over `32`. -/
def lawB (T : Finset Loc) : ℚ :=
  if (3 : Loc) ∈ T then (if (4 : Loc) ∈ T then 3 / 32 else 9 / 32)
  else (if (4 : Loc) ∈ T then 9 / 32 else 11 / 32)

/-- Probability that exactly the locations in `T` succeed: `β₀` is Bernoulli(9/10), independent of the block, and the
block's nonempty patterns are scaled by `t`, the empty pattern taking the rest, `1 - 789 t / 800`. -/
def μ (T : Finset Loc) : ℚ :=
  (if (0 : Loc) ∈ T then 9 / 10 else 1 / 10) *
    (if (T ∩ blk).Nonempty then t * lawA T * lawB T else 1 - 789 * t / 800)

theorem μ_nonneg : ∀ T : Finset Loc, 0 ≤ μ T := by decide +kernel

theorem μ_sum : ∑ T : Finset Loc, μ T = 1 := by decide +kernel

/-- `Pr(S)` is the probability under `μ` that all of `S` succeeds. -/
theorem pr_eq_sum : ∀ S : Finset Loc, pr S = ∑ T ∈ univ.filter (fun T => S ⊆ T), μ T := by
  decide +kernel

theorem pr_pos : ∀ S : Finset Loc, 0 < pr S := by decide +kernel

/-! ## Complete reducibility (Definitions 8 and 9 of the paper) -/

/-- `Pr(S | C) = Pr(S ∪ C) / Pr(C)`. -/
def cond (S C : Finset Loc) : ℚ := pr (S ∪ C) / pr C

/-- Co-independence of `A` and `B` (Definition 8), for nonempty `A' ⊆ A`, `B' ⊆ B`, `a ∈ A`, `b ∈ B`. -/
def CoIndep (A B : Finset Loc) : Prop :=
  ∀ A' ∈ A.powerset, A' ≠ ∅ → ∀ B' ∈ B.powerset, B' ≠ ∅ → ∀ a ∈ A, ∀ b ∈ B,
    cond A' B' = cond A' {b} ∧ cond B' A' = cond B' {a} ∧
      cond A' {a, b} = cond A' {a} ∧ cond B' {a, b} = cond B' {b}

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
instance (A B : Finset Loc) : Decidable (CoIndep A B) := by unfold CoIndep; infer_instance

/-- `Y` is reducible: it splits into nonempty co-independent parts (Definition 9). -/
def Reducible (Y : Finset Loc) : Prop :=
  ∃ A ∈ Y.powerset, A ≠ ∅ ∧ Y \ A ≠ ∅ ∧ CoIndep A (Y \ A)

set_option synthInstance.maxSize 1024 in
instance (Y : Finset Loc) : Decidable (Reducible Y) := by unfold Reducible; infer_instance

/-- The distribution is completely reducible: every set of at least two locations is reducible. -/
theorem completelyReducible : ∀ Y : Finset Loc, 2 ≤ Y.card → Reducible Y := by decide +kernel

/-- The only co-independent split of all five locations is `{0} | {1,2,3,4}`. -/
theorem top_split_unique :
    ∀ A ∈ (univ : Finset Loc).powerset, A ≠ ∅ → univ \ A ≠ ∅ → CoIndep A (univ \ A) →
      A = {0} ∨ A = blk := by
  decide +kernel

/-- The only co-independent split of the block is `{1,2} | {3,4}`. -/
theorem block_split_unique :
    ∀ A ∈ blk.powerset, A ≠ ∅ → blk \ A ≠ ∅ → CoIndep A (blk \ A) →
      A = {1, 2} ∨ A = {3, 4} := by
  decide +kernel

/-! ## The Bayesian factors (Theorem 11 of the paper): `Pr(a_{w0} | a_{w̄}) / Pr(a_{w0} | a_{w1})` -/

/-- Node `{1,2}`: children `{1}`, `{2}`, sibling `{3,4}`. -/
theorem factor_12 : ∀ b ∈ ({3, 4} : Finset Loc), cond {1} {b} / cond {1} {2} = 3 / 2 := by decide +kernel

/-- Node `{3,4}`: children `{3}`, `{4}`, sibling `{1,2}`. -/
theorem factor_34 : ∀ a ∈ ({1, 2} : Finset Loc), cond {3} {a} / cond {3} {4} = 3 / 2 := by decide +kernel

/-- Node `{1,2,3,4}`: children `{1,2}`, `{3,4}`, sibling `{0}`. -/
theorem factor_block : ∀ x ∈ ({1, 2} : Finset Loc), ∀ y ∈ ({3, 4} : Finset Loc),
    cond {x} {0} / cond {x} {y} = 101 / 100 := by decide +kernel

/-! ## The game -/

/-- All orders of the five locations (`σ ∈ orders ↔ σ` is a permutation of `[0,1,2,3,4]`). -/
def orders : List (List Loc) := (List.finRange 5).permutations'

theorem mem_orders {σ : List Loc} : σ ∈ orders ↔ σ.Perm (List.finRange 5) := List.mem_permutations'

theorem orders_nodup : orders.Nodup := by decide +kernel

/-- The orders as a finite set. -/
def ordersF : Finset (List Loc) := ⟨orders, orders_nodup⟩

/-- The Searcher's payoff: the probability that every visit up to and including the one to `h` succeeds. -/
def payoff (σ : List Loc) (h : Loc) : ℚ := pr (σ.take (σ.idxOf h + 1)).toFinset

/-- The tree's internal nodes, each with the leaf sets of its two children. -/
def nodes : List (Finset Loc × Finset Loc) := [({0}, blk), ({1, 2}, {3, 4}), ({1}, {2}), ({3}, {4})]

/-- Backjumping: at every internal node, the first two visits among its leaves go to different children. -/
def Backjumping (σ : List Loc) : Prop :=
  ∀ p ∈ nodes,
    ((σ.filter (· ∈ p.1 ∪ p.2)).getD 0 0 ∈ p.1 ↔ (σ.filter (· ∈ p.1 ∪ p.2)).getD 1 0 ∉ p.1)

instance (σ : List Loc) : Decidable (Backjumping σ) := by unfold Backjumping; infer_instance

/-- The Hider strategy `x*`, proportional to `5, 54, 54, 135, 135`. -/
def xs : Loc → ℚ := ![5 / 383, 54 / 383, 54 / 383, 135 / 383, 135 / 383]

/-- The value of the game. -/
def V : ℚ := 57946023 / 306400000

/-- The Searcher strategy of Table 1. -/
def q (σ : List Loc) : ℚ :=
  if σ = [1, 3, 0, 4, 2] then 314581077 / 1828265820
  else if σ = [2, 4, 0, 3, 1] then 131904031 / 1828265820
  else if σ = [2, 4, 3, 0, 1] then 183622172 / 1828265820
  else if σ = [3, 2, 0, 4, 1] then 597741207 / 1828265820
  else if σ = [4, 1, 0, 3, 2] then 600417333 / 1828265820
  else 0

/-- `y` is a Searcher strategy (a probability distribution on the orders) guaranteeing `W` against every
hiding place. -/
def Guarantees (y : List Loc → ℚ) (W : ℚ) : Prop :=
  (∀ σ ∈ ordersF, 0 ≤ y σ) ∧ ∑ σ ∈ ordersF, y σ = 1 ∧
    ∀ h : Loc, W ≤ ∑ σ ∈ ordersF, y σ * payoff σ h

theorem xs_nonneg : ∀ h, 0 ≤ xs h := by decide +kernel

theorem xs_sum : ∑ h, xs h = 1 := by decide +kernel

/-- The Hider strategy holds every order to at most `V` (the appendix table). -/
theorem hider_bound : ∀ σ ∈ ordersF, ∑ h, xs h * payoff σ h ≤ V := by decide +kernel

/-- Orders that visit `0` first or second earn strictly less than `V` against `x*` (the appendix table). -/
theorem early_zero_lt : ∀ σ ∈ ordersF, σ.idxOf 0 < 2 → ∑ h, xs h * payoff σ h < V := by decide +kernel

/-- Backjumping at the root forces location `0` into the first two visits. -/
theorem backjumping_zero_early : ∀ σ ∈ ordersF, Backjumping σ → σ.idxOf 0 < 2 := by decide +kernel

/-- The strategy `q` guarantees `V`. -/
theorem q_guarantees : Guarantees q V := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- No Searcher strategy guarantees more than `V`. -/
theorem guarantee_le {y : List Loc → ℚ} {W : ℚ} (hy : Guarantees y W) : W ≤ V := by
  obtain ⟨hnn, hsum, hcol⟩ := hy
  calc W = ∑ h, xs h * W := by rw [← Finset.sum_mul, xs_sum, one_mul]
    _ ≤ ∑ h, xs h * ∑ σ ∈ ordersF, y σ * payoff σ h :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hcol h) (xs_nonneg h)
    _ = ∑ σ ∈ ordersF, y σ * ∑ h, xs h * payoff σ h := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ => by ring
    _ ≤ ∑ σ ∈ ordersF, y σ * V :=
        Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hider_bound σ hσ) (hnn σ hσ)
    _ = V := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Conjecture 14 fails.** Every optimal Searcher strategy (one guaranteeing the value `V`) gives probability zero
to every backjumping order. -/
theorem optimal_no_backjump {y : List Loc → ℚ} (hy : Guarantees y V) :
    ∀ σ ∈ ordersF, Backjumping σ → y σ = 0 := by
  obtain ⟨hnn, hsum, hcol⟩ := hy
  set X : List Loc → ℚ := fun σ => ∑ h, xs h * payoff σ h
  -- `Σ y σ (V - X σ) ≤ 0`, and every term is nonnegative
  have htot : ∑ σ ∈ ordersF, y σ * (V - X σ) ≤ 0 := by
    have h1 : V ≤ ∑ σ ∈ ordersF, y σ * X σ := by
      calc V = ∑ h, xs h * V := by rw [← Finset.sum_mul, xs_sum, one_mul]
        _ ≤ ∑ h, xs h * ∑ σ ∈ ordersF, y σ * payoff σ h :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hcol h) (xs_nonneg h)
        _ = ∑ σ ∈ ordersF, y σ * X σ := by
            simp_rw [X, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ => by ring
    have h2 : ∑ σ ∈ ordersF, y σ * (V - X σ) = V - ∑ σ ∈ ordersF, y σ * X σ := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    linarith
  have hterm : ∀ σ ∈ ordersF, 0 ≤ y σ * (V - X σ) := fun σ hσ =>
    mul_nonneg (hnn σ hσ) (sub_nonneg.2 (hider_bound σ hσ))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (le_antisymm htot (Finset.sum_nonneg hterm))
  intro σ hσ hbj
  have hgap : 0 < V - X σ := sub_pos.2 (early_zero_lt σ hσ (backjumping_zero_early σ hσ hbj))
  have := hzero σ hσ
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h hgap.ne'

/-- The counterexample in one statement: complete reducibility, Bayesian factors above one, the value `V` attained,
and no optimal Searcher strategy using a backjumping order. -/
theorem conjecture14_counterexample :
    (∀ Y : Finset Loc, 2 ≤ Y.card → Reducible Y) ∧ (1 : ℚ) < 3 / 2 ∧ (1 : ℚ) < 101 / 100 ∧
      Guarantees q V ∧ (∀ y W, Guarantees y W → W ≤ V) ∧
      (∀ y, Guarantees y V → ∀ σ ∈ ordersF, Backjumping σ → y σ = 0) :=
  ⟨completelyReducible, by norm_num, by norm_num, q_guarantees, fun _ _ hy => guarantee_le hy,
    fun _ hy => optimal_no_backjump hy⟩

end BackjumpingCounterexample
