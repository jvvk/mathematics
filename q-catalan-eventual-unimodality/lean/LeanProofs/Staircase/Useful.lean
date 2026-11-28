import Mathlib
import LeanProofs.Staircase.Tube

/-!
# Lemma `lem:useful` (CF5)

Constants `a = 1/64`, `A = 16`, `κ = 1/256`, `L₀ = 2^34`, `r = 2^24`, `E = 337 + 48 r`. A block is a word `c` of
`2L` steps started at height `h`; it is *useful* if the exchanged word (second half, then first half) is
nonnegative from `h` and `κ√L ≤ e ≤ 2κ√L`, where `e = |x₁ - x₂|/2` for the half displacements `x₁, x₂`.

For `L ≥ L₀` and even `v, v' ≥ a√L` with `|v' - v| ≤ A√L`:
  `2^{-E} · #{nonnegative c from v to v'} ≤ #{useful nonnegative c from v to v'}`.
Proof as in the paper: concatenate two tube halves (Proposition `prop:tube` with `K = A/2 + 2κ`, `ρ = a/2`)
over the admissible first-half displacements `x` (`κ√L ≤ |x - D'/2| ≤ 2κ√L`, `x ≡ L`), and compare with all
`2L`-step words from `v` to `v'`.
-/

open Finset Staircase.Reflection Staircase.QChain Staircase.ChunkTube Staircase.BinomBounds Staircase.Tube

namespace Staircase.Useful

noncomputable def a : ℝ := 1 / 64
noncomputable def A : ℝ := 16
noncomputable def κ : ℝ := 1 / 256
def L₀ : ℕ := 2 ^ 34
def rU : ℕ := 2 ^ 24
def E : ℕ := 337 + 48 * rU

/-- The exchanged block. -/
def swapL (L : ℕ) (c : List Bool) : List Bool := c.drop L ++ c.take L

/-- Usefulness of a block `c` started at height `h`. -/
def Useful (L : ℕ) (h : ℤ) (c : List Bool) : Prop :=
  nnB h (swapL L c) = true ∧
    κ * Real.sqrt L ≤ |((QJump.X (c.take L) - QJump.X (c.drop L) : ℤ) : ℝ)| / 2 ∧
    |((QJump.X (c.take L) - QJump.X (c.drop L) : ℤ) : ℝ)| / 2 ≤ 2 * κ * Real.sqrt L

/-! ## Tubes far from the axis are nonnegative -/

lemma nnB_iff (h : ℤ) (l : List Bool) : nnB h l = true ↔ ∀ k ≤ l.length, 0 ≤ endpt h (l.take k) := by
  rw [← confB_eq_nnB (h + l.length) l h le_rfl, confB_iff]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have := endpt_le h (l.take k)
  rw [List.length_take] at this
  constructor
  · exact fun h' => h'.1
  · intro h'; exact ⟨h', by have : min k l.length ≤ l.length := min_le_right _ _; omega⟩

lemma tube_nonneg {s R : ℝ} {l : List Bool} (hl : Tube s R l) (h : ℤ)
    (h0 : R ≤ h) (h1 : R ≤ h + l.length * s) : nnB h l = true := by
  rw [nnB_iff]
  intro k hk
  have ht := hl k hk
  rw [abs_le] at ht
  rw [QJump.endpt_shift]
  have hk' : (k : ℝ) ≤ l.length := by exact_mod_cast hk
  have hlin : R ≤ h + k * s := by
    rcases le_or_gt 0 s with hs | hs
    · nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · nlinarith
  have : (0 : ℝ) ≤ h + QJump.X (l.take k) := by
    unfold QJump.X; linarith
  exact_mod_cast this

/-! ## Numerical constants -/

lemma K_def : (A / 2 + 2 * κ : ℝ) = 1025 / 128 := by unfold A κ; norm_num

lemma rr_val : rr (1025 / 128) (1 / 128) = rU := by
  unfold rr rU
  have hX : (max (max (1024 / (1 / 128 : ℝ) ^ 2) (64 * (1025 / 128) / (1 / 128))) 2 : ℝ) =
      ((2 ^ 24 : ℕ) : ℝ) := by norm_num
  rw [hX, Nat.ceil_natCast]

lemma sqrt_2r : Real.sqrt (2 * (rU : ℝ)) < 6144 := by
  rw [Real.sqrt_lt' (by norm_num)]; unfold rU; norm_num

lemma DD_lt : DD (1025 / 128) (1 / 128) < 2 := by
  unfold DD eps
  rw [rr_val]
  have h := sqrt_2r
  have h0 : 0 ≤ Real.sqrt (2 * (rU : ℝ)) := Real.sqrt_nonneg _
  have hc : (2 * (1025 / 128) / ((rU : ℕ) : ℝ) + 2 * (1 / 128 / 64)) ≤ 1 / 4000 := by
    unfold rU; norm_num
  calc (2 * (1025 / 128) / ((rU : ℕ) : ℝ) + 2 * (1 / 128 / 64)) * Real.sqrt (2 * (rU : ℝ))
      ≤ 1 / 4000 * 6144 := mul_le_mul hc h.le h0 (by norm_num)
    _ < 2 := by norm_num

lemma DD_nonneg : 0 ≤ DD (1025 / 128) (1 / 128) := by unfold DD eps; positivity

lemma LT_le : Tube.LT (1025 / 128) (1 / 128) ≤ L₀ := by
  unfold Tube.LT L₀
  apply Nat.ceil_le.2
  rw [rr_val]
  have hD := DD_lt
  have hD0 := DD_nonneg
  unfold eps rU
  push_cast
  refine max_le (max_le (by norm_num) (by norm_num)) (max_le (by norm_num) ?_)
  have : (DD (1025 / 128) (1 / 128) + 2) ^ 2 ≤ 16 := by nlinarith
  nlinarith

lemma cD_ge : (2 : ℝ) ^ (-(9 : ℤ)) ≤ cD (1025 / 128) (1 / 128) := by
  unfold cD
  have hD := DD_lt
  have hD0 := DD_nonneg
  have h1 : Real.exp (-4) ≤ Real.exp (-(DD (1025 / 128) (1 / 128)) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : (2 : ℝ) ^ (-(7 : ℤ)) ≤ Real.exp (-4) := by
    have he := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
    have h5 : Real.exp 4 < 128 := by rw [h4]; norm_num at h3; linarith
    rw [Real.exp_neg, show (2 : ℝ) ^ (-(7 : ℤ)) = 1 / 128 by norm_num, one_div]
    exact inv_anti₀ (Real.exp_pos 4) h5.le
  have : (2 : ℝ) ^ (-(9 : ℤ)) = 1 / 4 * (2 : ℝ) ^ (-(7 : ℤ)) := by norm_num
  rw [this]; exact mul_le_mul_of_nonneg_left (h2.trans h1) (by norm_num)

lemma tau_ge : (2 : ℝ) ^ (-(24 * rU : ℤ)) ≤ tau (1025 / 128) (1 / 128) := by
  unfold tau
  rw [rr_val]
  have hc := cD_ge
  have he : eps (1 / 128) / 2 = 2 ^ (-(14 : ℤ)) := by unfold eps; norm_num
  rw [he]
  have hr : rU = (rU - 1) + 1 := by unfold rU; norm_num
  have hcd : (2 : ℝ) ^ (-(10 : ℤ)) ≤ cD (1025 / 128) (1 / 128) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; have : (2 : ℝ) ^ (-(10 : ℤ)) * 2 = 2 ^ (-(9 : ℤ)) := by norm_num
    linarith
  calc (2 : ℝ) ^ (-(24 * rU : ℤ))
      ≤ 1 / Real.sqrt 2 * ((2 : ℝ) ^ (-(14 : ℤ))) ^ (rU - 1) * ((2 : ℝ) ^ (-(10 : ℤ))) ^ rU := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        have hs : 1 / Real.sqrt 2 ≥ 1 / 2 := by
          have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          exact one_div_le_one_div_of_le (by positivity) this
        have hmain : (2 : ℝ) ^ (-(24 * rU : ℤ)) * 2 ≤
            (2 : ℝ) ^ (-14 * ((rU - 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-10 * (rU : ℤ)) := by
          rw [← zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-(24 * rU : ℤ)) * 2 =
            (2 : ℝ) ^ (-(24 * rU : ℤ) + 1) by rw [zpow_add_one₀ (by norm_num)]]
          apply zpow_le_zpow_right₀ (by norm_num)
          unfold rU; push_cast
        have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-14 * ((rU - 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-10 * (rU : ℤ)) := by positivity
        calc (2 : ℝ) ^ (-(24 * rU : ℤ)) = (2 : ℝ) ^ (-(24 * rU : ℤ)) * 2 * (1 / 2) := by ring
          _ ≤ ((2 : ℝ) ^ (-14 * ((rU - 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-10 * (rU : ℤ))) * (1 / Real.sqrt 2) :=
              mul_le_mul hmain hs (by norm_num) hp
          _ = _ := by ring
    _ ≤ _ := by gcongr

/-! ## The count -/

open Classical in
/-- All `2L`-step words from `v` to `v'`: `F_{2L}(v' - v)` of them. -/
lemma all_le (L : ℕ) (v v' : ℤ) :
    (((words (2 * L)).filter (fun c => nnB v c = true ∧ endpt v c = v')).card : ℝ) ≤ F (2 * L) (v' - v) := by
  have h1 : ((words (2 * L)).filter (fun c => nnB v c = true ∧ endpt v c = v')).card ≤
      cnt (v - (2 * L : ℕ)) (v + (2 * L : ℕ)) (2 * L) v v' := by
    unfold cnt
    apply card_le_card
    intro c hc
    simp only [mem_filter, mem_words] at hc ⊢
    refine ⟨hc.1, TwoBarrier.confB_of_wide _ _ c v (by rw [hc.1]; omega) (by rw [hc.1]), hc.2.2⟩
  rw [BridgeReflection.free_count _ _ _ (2 * L) v (by omega) (by omega)] at h1
  exact_mod_cast h1

open Classical in
/-- A first half in the `x`-tube and a second half in the `(D' - x)`-tube give a useful block. -/
lemma concat_mem (L : ℕ) (v v' x : ℤ) (R : ℝ) (hR0 : R ≤ v) (hR1 : R ≤ v') (hRx : R ≤ v + x)
    (hRy : R ≤ v + (v' - v - x)) (c₁ c₂ : List Bool)
    (h₁ : c₁ ∈ (words L).filter (fun c => endpt 0 c = x ∧ Tube ((x : ℝ) / L) R c))
    (h₂ : c₂ ∈ (words L).filter (fun c => endpt 0 c = v' - v - x ∧ Tube (((v' - v - x : ℤ) : ℝ) / L) R c))
    (hL : 0 < L) (hu : κ * Real.sqrt L ≤ |((x - (v' - v - x) : ℤ) : ℝ)| / 2 ∧
      |((x - (v' - v - x) : ℤ) : ℝ)| / 2 ≤ 2 * κ * Real.sqrt L) :
    c₁ ++ c₂ ∈ (words (2 * L)).filter (fun c => (nnB v c = true ∧ endpt v c = v') ∧ Useful L v c) := by
  simp only [mem_filter, mem_words] at h₁ h₂ ⊢
  obtain ⟨hl1, he1, ht1⟩ := h₁
  obtain ⟨hl2, he2, ht2⟩ := h₂
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs1 : (L : ℝ) * ((x : ℝ) / L) = x := by field_simp
  have hs2 : (L : ℝ) * (((v' - v - x : ℤ) : ℝ) / L) = ((v' - v - x : ℤ) : ℝ) := by field_simp
  have hn1 : ∀ h : ℤ, R ≤ h → R ≤ h + x → nnB h c₁ = true := fun h a b =>
    tube_nonneg ht1 h a (by rw [hl1, hs1]; exact b)
  have hn2 : ∀ h : ℤ, R ≤ h → R ≤ h + (v' - v - x) → nnB h c₂ = true := fun h a b =>
    tube_nonneg ht2 h a (by rw [hl2, hs2]; push_cast at b ⊢; exact b)
  have hx1 : QJump.X c₁ = x := he1
  have hx2 : QJump.X c₂ = v' - v - x := he2
  refine ⟨by rw [List.length_append, hl1, hl2]; ring, ⟨?_, ?_⟩, ?_⟩
  · rw [nnB_append, hn1 v hR0 hRx, Bool.true_and, QJump.endpt_shift, hx1]
    exact hn2 (v + x) (by push_cast; exact hRx) (by push_cast at hRy ⊢; linarith)
  · rw [endpt_append, QJump.endpt_shift (endpt v c₁), QJump.endpt_shift v c₁, hx1, hx2]; ring
  · unfold Useful swapL
    rw [List.drop_left' hl1, List.take_left' hl1, nnB_append, hn2 v hR0 hRy, Bool.true_and,
      QJump.endpt_shift, hx2]
    refine ⟨hn1 _ (by push_cast at hRy ⊢; linarith) (by push_cast at hR1 ⊢; linarith), ?_⟩
    rw [hx1]; exact hu

open Classical in
/-- Concatenations of tube halves over the admissible `x`. -/
lemma sum_le_target (L : ℕ) (hL : 0 < L) (v v' : ℤ) (R : ℝ) (Xs : Finset ℤ)
    (hX : ∀ x ∈ Xs, R ≤ v ∧ R ≤ v' ∧ R ≤ v + x ∧ R ≤ v + (v' - v - x) ∧
      κ * Real.sqrt L ≤ |((x - (v' - v - x) : ℤ) : ℝ)| / 2 ∧
      |((x - (v' - v - x) : ℤ) : ℝ)| / 2 ≤ 2 * κ * Real.sqrt L) :
    ∑ x ∈ Xs, tubeCount ((x : ℝ) / L) R L x * tubeCount (((v' - v - x : ℤ) : ℝ) / L) R L (v' - v - x) ≤
      ((words (2 * L)).filter (fun c => (nnB v c = true ∧ endpt v c = v') ∧ Useful L v c)).card := by
  unfold tubeCount
  simp_rw [← card_product]
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => p.2.1 ++ p.2.2) ?_ ?_
  · rintro ⟨x, c₁, c₂⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product] at hp
    obtain ⟨hx, h1, h2⟩ := hp
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hX x hx
    exact concat_mem L v v' x R a0 a1 a2 a3 c₁ c₂ h1 h2 hL ⟨a4, a5⟩
  · rintro ⟨x₁, c₁, d₁⟩ h1 ⟨x₂, c₂, d₂⟩ h2 heq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter, mem_words] at h1 h2
    simp only at heq
    obtain ⟨rfl, rfl⟩ := List.append_inj heq (by rw [h1.2.1.1, h2.2.1.1])
    have : x₁ = x₂ := by rw [← h1.2.1.2.1, ← h2.2.1.2.1]
    subst this; rfl

/-- `F_L(y) ≥ 2^L · 2^{-164}/√L` for the half displacements. -/
lemma F_lower (L : ℕ) (hL : L₀ ≤ L) (y : ℤ) (hA : Attainable L y) (hy : |(y : ℝ)| ≤ 1025 / 128 * Real.sqrt L) :
    (2 : ℝ) ^ L * ((2 : ℝ) ^ (-(164 : ℤ)) / Real.sqrt L) ≤ F L y := by
  rw [TwoBarrier.F_eq_p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm : 16 * ((1025 / 128 : ℝ) + 2) ^ 2 ≤ L := by
    have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    unfold L₀ at this; push_cast at this; nlinarith
  have hp := p_ge (by norm_num) hm hA hy
  refine le_trans ?_ hp
  gcongr
  have he : (2 : ℝ) ^ (-(164 : ℤ)) ≤ 1 / 4 * Real.exp (-65) := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h65 : Real.exp 65 < 3 ^ 65 := by
      rw [show (65 : ℝ) = (65 : ℕ) by norm_num, ← Real.exp_one_pow]
      exact pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
    rw [Real.exp_neg]
    have : (1 : ℝ) / 4 * (3 ^ 65)⁻¹ ≤ 1 / 4 * (Real.exp 65)⁻¹ := by
      gcongr
    refine le_trans ?_ this
    norm_num
  refine he.trans ?_
  gcongr
  norm_num

open Classical in
/-- **Lemma `lem:useful`.** -/
theorem useful_count (L : ℕ) (hL : L₀ ≤ L) (v v' : ℤ) (hv : Even v) (hv' : Even v')
    (hva : a * Real.sqrt L ≤ v) (hva' : a * Real.sqrt L ≤ v') (hvv : |((v' - v : ℤ) : ℝ)| ≤ A * Real.sqrt L) :
    (2 : ℝ) ^ (-(E : ℤ)) * ((words (2 * L)).filter (fun c => nnB v c = true ∧ endpt v c = v')).card ≤
      ((words (2 * L)).filter (fun c => (nnB v c = true ∧ endpt v c = v') ∧ Useful L v c)).card := by
  have hLr : (2 : ℝ) ^ 34 ≤ L := by have h := hL; unfold L₀ at h; exact_mod_cast h
  have hLpos : (0 : ℝ) < L := by linarith [show (0 : ℝ) < 2 ^ 34 by positivity]
  have hL0 : 0 < L := by exact_mod_cast hLpos
  set sL := Real.sqrt (L : ℝ)
  have hsL : 0 < sL := Real.sqrt_pos.2 hLpos
  have hsL2 : sL ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsL17 : (2 : ℝ) ^ 17 ≤ sL := by
    rw [show (2 : ℝ) ^ 17 = Real.sqrt ((2 ^ 17) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hLr)
  set D' : ℤ := v' - v
  set R : ℝ := 1 / 128 * sL with hRdef
  set c₀ : ℝ := (D' : ℝ) / 2 with hc0
  set Xs : Finset ℤ := wp L (c₀ + 3 / 2 * (κ * sL)) (κ * sL / 2) ∪ wp L (c₀ - 3 / 2 * (κ * sL)) (κ * sL / 2)
  have hκ : (2 : ℝ) ≤ κ * sL / 2 := by unfold κ; nlinarith
  -- the admissible displacements
  have hmemX : ∀ x ∈ Xs, κ * sL ≤ |(x : ℝ) - c₀| ∧ |(x : ℝ) - c₀| ≤ 2 * κ * sL ∧ Even ((x : ℤ) + L) := by
    intro x hx
    have hk0 : 0 ≤ κ * sL := by unfold κ; positivity
    rcases mem_union.1 hx with h | h
    · obtain ⟨h1, h2⟩ := wp_mem _ _ _ h
      rw [abs_le] at h1
      refine ⟨?_, ?_, h2⟩ <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · obtain ⟨h1, h2⟩ := wp_mem _ _ _ h
      rw [abs_le] at h1
      refine ⟨?_, ?_, h2⟩ <;> rw [abs_of_neg (by linarith)] <;> linarith
  have hcardX : κ * sL / 2 ≤ (Xs.card : ℝ) := by
    have hdisj : Disjoint (wp L (c₀ + 3 / 2 * (κ * sL)) (κ * sL / 2)) (wp L (c₀ - 3 / 2 * (κ * sL)) (κ * sL / 2)) := by
      rw [disjoint_left]
      intro x h1 h2
      have a1 := (wp_mem _ _ _ h1).1
      have a2 := (wp_mem _ _ _ h2).1
      rw [abs_le] at a1 a2
      have : 0 < κ * sL := by unfold κ; positivity
      linarith
    rw [card_union_of_disjoint hdisj]
    push_cast
    have := wp_card L (c₀ + 3 / 2 * (κ * sL)) (κ * sL / 2) hκ
    have := wp_card L (c₀ - 3 / 2 * (κ * sL)) (κ * sL / 2) hκ
    linarith
  -- bounds on the two half displacements
  have hhalf : ∀ x ∈ Xs, |(x : ℝ)| ≤ 1025 / 128 * sL ∧ |((D' - x : ℤ) : ℝ)| ≤ 1025 / 128 * sL := by
    intro x hx
    obtain ⟨-, h2, -⟩ := hmemX x hx
    have hD : |(D' : ℝ)| ≤ 16 * sL := by simpa [D', A] using hvv
    have hc : |c₀| ≤ 8 * sL := by simp only [c₀]; rw [abs_div]; norm_num; linarith
    unfold κ at h2
    constructor
    · calc |(x : ℝ)| = |((x : ℝ) - c₀) + c₀| := by ring_nf
        _ ≤ |(x : ℝ) - c₀| + |c₀| := abs_add_le _ _
        _ ≤ 1025 / 128 * sL := by linarith
    · calc |((D' - x : ℤ) : ℝ)| = |-((x : ℝ) - c₀) + c₀| := by simp only [c₀]; push_cast; ring_nf
        _ ≤ |-((x : ℝ) - c₀)| + |c₀| := abs_add_le _ _
        _ ≤ 1025 / 128 * sL := by rw [abs_neg]; linarith
  have hattX : ∀ x ∈ Xs, Attainable L x ∧ Attainable L (D' - x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hhalf x hx
    obtain ⟨-, -, hev⟩ := hmemX x hx
    have hKL : 1025 / 128 * sL ≤ L := by rw [← hsL2]; nlinarith
    have hDev : Even D' := hv'.sub hv
    refine ⟨⟨by exact_mod_cast h1.trans hKL, by rw [add_comm]; exact hev⟩,
      ⟨by exact_mod_cast h2.trans hKL, ?_⟩⟩
    have : (L : ℤ) + (D' - x) = D' - (x + L) + 2 * L := by ring
    rw [this]; exact (hDev.sub hev).add (even_two_mul _)
  -- the lower count
  have hτ := tau_ge
  have hLT := LT_le
  have hpair : ∀ x ∈ Xs, ((2 : ℝ) ^ (-(24 * rU : ℤ)) * ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-(164 : ℤ)) / sL))) ^ 2 ≤
      (tubeCount ((x : ℝ) / L) R L x : ℝ) * tubeCount (((v' - v - x : ℤ) : ℝ) / L) R L (v' - v - x) := by
    intro x hx
    obtain ⟨hA1, hA2⟩ := hattX x hx
    obtain ⟨hb1, hb2⟩ := hhalf x hx
    have t1 := Tube.tube (1025 / 128) (1 / 128) (by norm_num) (by norm_num) L (hLT.trans hL) x hA1 hb1
    have t2 := Tube.tube (1025 / 128) (1 / 128) (by norm_num) (by norm_num) L (hLT.trans hL) (D' - x) hA2 hb2
    have f1 := F_lower L hL x hA1 hb1
    have f2 := F_lower L hL (D' - x) hA2 hb2
    have q0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(24 * rU : ℤ)) * ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-(164 : ℤ)) / sL)) := by positivity
    have u1 : (2 : ℝ) ^ (-(24 * rU : ℤ)) * ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-(164 : ℤ)) / sL)) ≤
        tubeCount ((x : ℝ) / L) R L x :=
      le_trans (mul_le_mul hτ f1 (by positivity) (le_trans (by positivity) hτ)) t1
    have u2 : (2 : ℝ) ^ (-(24 * rU : ℤ)) * ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-(164 : ℤ)) / sL)) ≤
        tubeCount (((v' - v - x : ℤ) : ℝ) / L) R L (v' - v - x) :=
      le_trans (mul_le_mul hτ f2 (by positivity) (le_trans (by positivity) hτ)) t2
    rw [sq]; exact mul_le_mul u1 u2 q0 (le_trans q0 u1)
  have hXR : ∀ x ∈ Xs, R ≤ v ∧ R ≤ v' ∧ R ≤ v + x ∧ R ≤ v + (v' - v - x) ∧
      κ * Real.sqrt L ≤ |((x - (v' - v - x) : ℤ) : ℝ)| / 2 ∧
      |((x - (v' - v - x) : ℤ) : ℝ)| / 2 ≤ 2 * κ * Real.sqrt L := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hmemX x hx
    have hva2 : 1 / 64 * sL ≤ v := by simpa [a] using hva
    have hva2' : 1 / 64 * sL ≤ v' := by simpa [a] using hva'
    have he : |((x - (v' - v - x) : ℤ) : ℝ)| / 2 = |(x : ℝ) - c₀| := by
      simp only [c₀, D']; push_cast
      rw [show (x : ℝ) - (v' - v - x) = 2 * ((x : ℝ) - (v' - v) / 2) by ring, abs_mul]; norm_num
    rw [he]
    have hxl : |(x : ℝ) - c₀| ≤ 2 * κ * sL := h2
    rw [abs_le] at hxl
    unfold κ at hxl
    have hcc : c₀ = ((v' : ℝ) - v) / 2 := by rw [hc0]; simp [D']
    rw [hcc] at hxl
    push_cast
    refine ⟨by rw [hRdef]; linarith, by rw [hRdef]; linarith, by rw [hRdef]; linarith,
      by rw [hRdef]; linarith, h1, h2⟩
  have hsum := sum_le_target L hL0 v v' R Xs hXR
  -- assemble
  set q : ℝ := (2 : ℝ) ^ (-(24 * rU : ℤ)) * ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-(164 : ℤ)) / sL))
  have hlow : (Xs.card : ℝ) * q ^ 2 ≤
      ((words (2 * L)).filter (fun c => (nnB v c = true ∧ endpt v c = v') ∧ Useful L v c)).card := by
    have : (Xs.card : ℝ) * q ^ 2 ≤ ∑ x ∈ Xs, (tubeCount ((x : ℝ) / L) R L x : ℝ) *
        tubeCount (((v' - v - x : ℤ) : ℝ) / L) R L (v' - v - x) := by
      have h := sum_le_sum hpair
      rw [sum_const, nsmul_eq_mul] at h
      exact h
    refine this.trans ?_
    exact_mod_cast hsum
  have hall := all_le L v v'
  have hF : (F (2 * L) (v' - v) : ℝ) ≤ 4 ^ L / sL := by
    rw [TwoBarrier.F_eq_p]
    have := p_le_sqrt (m := 2 * L) (by omega) (v' - v)
    have h2 : Real.sqrt (2 / ((2 * L : ℕ) : ℝ)) = 1 / sL := by
      rw [show (2 : ℝ) / ((2 * L : ℕ) : ℝ) = 1 / L by push_cast; field_simp, Real.sqrt_div' 1 hLpos.le]
      simp [sL]
    rw [h2] at this
    calc (2 : ℝ) ^ (2 * L) * p (2 * L) (v' - v) ≤ 2 ^ (2 * L) * (1 / sL) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 ^ L / sL := by rw [pow_mul]; norm_num; ring
  refine le_trans ?_ hlow
  have hq1 : q = (2 : ℝ) ^ (-(24 * rU + 164 : ℤ)) * 2 ^ L / sL := by
    simp only [q]
    rw [show (-(24 * rU + 164 : ℤ)) = -(24 * rU : ℤ) + -164 by ring, zpow_add₀ two_ne_zero]
    ring
  have hq2 : q ^ 2 = (2 : ℝ) ^ (-(48 * rU + 328 : ℤ)) * 4 ^ L / L := by
    rw [hq1, div_pow, mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(24 * rU + 164 : ℤ))), ← zpow_mul, hsL2,
      ← pow_mul, show L * 2 = 2 * L by ring, pow_mul]
    norm_num
    rw [show ((-164 : ℤ) + -(24 * (rU : ℤ))) * 2 = -328 + -(48 * (rU : ℤ)) by ring]
  calc (2 : ℝ) ^ (-(E : ℤ)) * ((words (2 * L)).filter (fun c => nnB v c = true ∧ endpt v c = v')).card
      ≤ (2 : ℝ) ^ (-(E : ℤ)) * (4 ^ L / sL) := by gcongr; exact hall.trans hF
    _ = (κ * sL / 2) * ((2 : ℝ) ^ (-(48 * rU + 328 : ℤ)) * 4 ^ L / L) := by
        unfold E κ
        rw [← hsL2]
        have : (2 : ℝ) ^ (-((337 + 48 * rU : ℕ) : ℤ)) = 1 / 256 / 2 * (2 : ℝ) ^ (-(48 * rU + 328 : ℤ)) := by
          rw [show (1 : ℝ) / 256 / 2 = 2 ^ (-(9 : ℤ)) by norm_num, ← zpow_add₀ (by norm_num)]
          congr 1
        rw [this]; field_simp
        try ring
    _ ≤ (Xs.card : ℝ) * q ^ 2 := by rw [hq2]; gcongr

end Staircase.Useful
