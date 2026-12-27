import LeanProofs.CubeTiling.Colouring
import LeanProofs.CubeTiling.Supply

/-!
# Long lists of expressions in a random colouring (Lemma 10.3)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

variable {N : ℕ} [NeZero N]

theorem card_int_mul_eq {a : ℤ} (ha : a ≠ 0) (c : ZMod N) :
    #(univ.filter fun z : ZMod N => (a : ZMod N) * z = c) ≤ a.natAbs := by
  have h := card_mul_eq (M := N) a.natAbs (Int.natAbs_pos.2 ha)
  rcases Int.natAbs_eq a with h1 | h1
  · have e : (a : ZMod N) = (a.natAbs : ZMod N) := by
      conv_lhs => rw [h1]
      exact Int.cast_natCast _
    rw [e]; exact h c
  · have e : (a : ZMod N) = -(a.natAbs : ZMod N) := by
      conv_lhs => rw [h1]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e]
    simp only [neg_mul, neg_eq_iff_eq_neg]
    exact h (-c)

/-- The slope with index `k`. -/
def slope (k : Fin 13) : ℤ := (k : ℤ) - 6

/-- The value of an expression. -/
def ev (x : Fin 13 × ZMod N) (z : ZMod N) : ZMod N := (slope x.1 : ZMod N) * z + x.2

theorem ev_collide {l : ℕ} (x : Fin l → Fin 13 × ZMod N) (hx : Function.Injective x) :
    #(univ.filter fun z => ¬ Function.Injective fun i => ev (x i) z) ≤ 12 * l ^ 2 := by
  have h1 : (univ.filter fun z => ¬ Function.Injective fun i => ev (x i) z) ⊆
      (univ : Finset (Fin l × Fin l)).biUnion fun q => univ.filter fun z =>
        q.1 ≠ q.2 ∧ ev (x q.1) z = ev (x q.2) z := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hz
    obtain ⟨i, j, h, hij⟩ := hz
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨(i, j), hij, h⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 12 ?_).trans ?_)
  · rintro ⟨i, j⟩ -
    by_cases hij : i = j
    · simp [hij]
    by_cases hs : (x i).1 = (x j).1
    · refine le_trans (le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_))) (Nat.zero_le _)
      rintro z - ⟨-, h⟩
      simp only [ev, hs] at h
      exact hij (hx (Prod.ext hs (add_left_cancel h)))
    · have hne : slope (x i).1 - slope (x j).1 ≠ 0 := by
        intro h; apply hs; apply Fin.ext; unfold slope at h; omega
      refine le_trans (Finset.card_le_card ?_) ((card_int_mul_eq hne ((x j).2 - (x i).2)).trans ?_)
      · intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        have := hz.2
        unfold ev at this
        push_cast; linear_combination this
      · unfold slope
        have := (x i).1.isLt; have := (x j).1.isLt; omega
  · simp [Fintype.card_prod]; nlinarith

theorem ev_hit {k : Fin 13} (hk : slope k ≠ 0) (b q : ZMod N) :
    #(univ.filter fun z => ev (k, b) z = q) ≤ 6 := by
  refine le_trans (Finset.card_le_card ?_) ((card_int_mul_eq hk (q - b)).trans ?_)
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    unfold ev at hz
    linear_combination hz
  · unfold slope; have := k.isLt; omega

/-- The numerical condition: the number of lists is much smaller than the inverse of the failure
probability. -/
theorem lists_num (C : ℝ) (hC : 0 < C) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ l : ℕ, 0 < l → (l : ℝ) ≤ log N →
    12 * (l : ℝ) ^ 2 ≤ (N : ℝ) ^ (7 / 8 : ℝ) ∧
    C * (log N + 1) * (13 * N : ℝ) ^ l *
      (2 * exp (-(((N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 / (2 * N * (l * (6 : ℕ) : ℝ) ^ 2)))) ≤ 1 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 10 ^ 7 * (6 + 2 * C) := ⟨_, rfl⟩
  refine ⟨⌈exp X⌉₊, fun N hN l hlpos hl => ?_⟩
  have hNX : exp X ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := (exp_pos X).trans_le hNX
  obtain ⟨x, hx⟩ : ∃ x, x = log N := ⟨_, rfl⟩
  have hNx : (N : ℝ) = exp x := by rw [hx, exp_log hN0]
  have hXx : X ≤ x := by rw [hx, le_log_iff_exp_le hN0]; exact hNX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [mul_pos (show (0 : ℝ) < 10 ^ 7 by norm_num) (show 0 < 6 + 2 * C by linarith)]
  have hx1 : 1 ≤ x := hX1.trans hXx
  have hx0 : 0 < x := by linarith
  rw [← hx] at hl ⊢
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hexp : ∀ y : ℝ, 0 ≤ y → y ^ 6 / 720 ≤ exp y := fun y hy => by
    have := Real.pow_div_factorial_le_exp y hy 6
    simpa [Nat.factorial] using this
  have hxx : 10 ^ 7 * (6 + 2 * C) ≤ x ^ 2 := by nlinarith
  have hp : (N : ℝ) ^ (7 / 8 : ℝ) = exp (7 / 8 * x) := by
    rw [hNx, ← exp_mul]; ring_nf
  constructor
  · rw [hp]
    refine le_trans ?_ (hexp _ (by positivity))
    have h1 : (l : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have h2 : (10 : ℝ) ^ 5 ≤ x ^ 2 := by nlinarith
    have h3 : (10 : ℝ) ^ 5 * x ^ 2 ≤ x ^ 2 * x ^ 2 * x ^ 2 := by
      have : x ^ 2 ≤ x ^ 2 * x ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
    have h1 : (13 * N : ℝ) ^ l ≤ exp ((x + 3) * x) := by
      have h13 : (13 : ℝ) ≤ exp 3 := by
        have h2 : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
        rw [h3]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 3)
      calc (13 * N : ℝ) ^ l ≤ (exp (x + 3)) ^ l := by
            refine pow_le_pow_left₀ (by positivity) ?_ l
            rw [exp_add, hNx, mul_comm]
            exact mul_le_mul_of_nonneg_left h13 (exp_pos _).le
        _ = exp (l * (x + 3)) := by rw [← exp_nat_mul]
        _ ≤ _ := exp_le_exp.2 (by nlinarith)
    have h2 : C * (x + 1) * 2 ≤ exp (2 * C * (x + 1)) := by
      have := add_one_le_exp (2 * C * (x + 1)); linarith
    have h3 : x ^ 4 / 400000 ≤ ((N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 / (2 * N * (l * (6 : ℕ) : ℝ) ^ 2) := by
      rw [hp, hNx, ← exp_nat_mul, div_le_div_iff₀ (by norm_num) (by positivity)]
      have e1 : exp ((2 : ℕ) * (7 / 8 * x)) = exp x * exp (3 / 4 * x) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [e1]
      have h4 := hexp (3 / 4 * x) (by positivity)
      have h5 : (l : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hl0 hl 2
      have h6 : x ^ 4 * (72 * (l : ℝ) ^ 2) ≤ exp (3 / 4 * x) * 400000 := by
        calc x ^ 4 * (72 * (l : ℝ) ^ 2) ≤ x ^ 4 * (72 * x ^ 2) := by gcongr
          _ = 72 * x ^ 6 := by ring
          _ ≤ ((3 / 4 * x) ^ 6 / 720) * 400000 := by
              have : 0 ≤ x ^ 6 := by positivity
              nlinarith
          _ ≤ _ := by gcongr
      calc x ^ 4 * (2 * exp x * (l * (6 : ℕ) : ℝ) ^ 2) = exp x * (x ^ 4 * (72 * (l : ℝ) ^ 2)) := by
            push_cast; ring
        _ ≤ exp x * (exp (3 / 4 * x) * 400000) := by gcongr
        _ = _ := by ring
    have h7 : 2 * C * (x + 1) + (x + 3) * x ≤ x ^ 4 / 400000 := by
      have h8 : 2 * C * (x + 1) + (x + 3) * x ≤ (4 * C + 4) * x ^ 2 := by nlinarith
      have h9 : (4 * C + 4) * 400000 ≤ x ^ 2 := by nlinarith
      have h10 : 0 ≤ x ^ 2 := by positivity
      nlinarith
    calc _ = (C * (x + 1) * 2) * (13 * N : ℝ) ^ l *
          exp (-(((N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 / (2 * N * (l * (6 : ℕ) : ℝ) ^ 2))) := by ring
      _ ≤ exp (2 * C * (x + 1)) * exp ((x + 3) * x) * exp (-(x ^ 4 / 400000)) := by gcongr
      _ = exp (2 * C * (x + 1) + (x + 3) * x - x ^ 4 / 400000) := by
          rw [← exp_add, ← exp_add]; congr 1
      _ ≤ 1 := by rw [exp_le_one_iff]; linarith

/-- **Lemma 10.3.** With probability at least `1 - η`, for every class of colours in a finite family
and every list of `l ≤ log N` different expressions `a z + b` with `0 < |a| ≤ 6`, the number of `z` for
which all values have a colour of the class is `N α ^ l` up to `2 N ^ (7/8)`. -/
theorem lists_good {Col C : Type} [Fintype Col] [Fintype C] [Nonempty C] {η : ℝ} (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ (p : Law Col) (K : C → Finset Col),
      prob (product fun _ : ZMod N => p) (fun χ => ¬ ∀ c, ∀ l : ℕ, 0 < l → (l : ℝ) ≤ log N →
        ∀ x : Fin l → Fin 13 × ZMod N, Function.Injective x → (∀ i, slope (x i).1 ≠ 0) →
          |(#(univ.filter fun z => ∀ i, χ (ev (x i) z) ∈ K c) : ℝ) - classProb p (K c) ^ l * N| ≤
            2 * (N : ℝ) ^ (7 / 8 : ℝ)) ≤ η := by
  have hCpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  obtain ⟨N0, hN0⟩ := lists_num (Fintype.card C / η) (by positivity)
  refine ⟨N0, fun N _ hN p K => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlog : 0 ≤ log N := log_nonneg hN1
  let P := product fun _ : ZMod N => p
  let w : ℝ := (N : ℝ) ^ (7 / 8 : ℝ)
  have hw : 0 < w := by positivity
  let ι := C × Fin (⌊log N⌋₊)
  -- the lists of one length
  let V : (q : ι) → (Fin (q.2.1 + 1) → Fin 13 × ZMod N) → (ZMod N → Col) → Prop := fun q x χ =>
    Function.Injective x ∧ (∀ i, slope (x i).1 ≠ 0) ∧
      2 * w < |(#(univ.filter fun z => ∀ i, χ (ev (x i) z) ∈ K q.1) : ℝ) -
        classProb p (K q.1) ^ (q.2.1 + 1) * N|
  have hlen : ∀ q : ι, ((q.2.1 + 1 : ℕ) : ℝ) ≤ log N := fun q =>
    (by exact_mod_cast q.2.2 : ((q.2.1 + 1 : ℕ) : ℝ) ≤ (⌊log N⌋₊ : ℝ)).trans (Nat.floor_le hlog)
  have hV : ∀ q x, prob P (V q x) ≤
      2 * exp (-(w ^ 2 / (2 * N * (((q.2.1 + 1 : ℕ) : ℝ) * (6 : ℕ)) ^ 2))) := by
    intro q x
    by_cases hx : Function.Injective x ∧ ∀ i, slope (x i).1 ≠ 0
    · have h1 := expr_tail p (K q.1) (l := q.2.1 + 1) (fun i z => ev (x i) z) (fun _ => (1 : ℝ))
        (by simp) (D := 6) (fun i s => ev_hit (hx.2 i) _ _) (E := w) (by
          refine le_trans ?_ (hN0 N hN (q.2.1 + 1) (Nat.succ_pos _) (hlen q)).1
          exact_mod_cast ev_collide x hx.1) hw.le (Nat.succ_pos _) (by norm_num) Fintype.card_pos
      rw [ZMod.card] at h1
      refine le_trans ?_ h1
      unfold prob
      refine mono _ fun χ => ?_
      by_cases hc : V q x χ
      · rw [if_pos hc, if_pos]
        have := hc.2.2
        simp only [one_mul, Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
        linarith
      · rw [if_neg hc]; split_ifs <;> norm_num
    · rw [prob_false P fun χ h => hx ⟨h.1, h.2.1⟩]; positivity
  have h1 : ∀ q : ι, prob P (fun χ => ∃ x, V q x χ) ≤ η / (Fintype.card C * (log N + 1)) := by
    intro q
    refine (union_bound P _ (V q) fun χ h => h).trans ((Finset.sum_le_sum fun x _ => hV q x).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ZMod.card]
    have h2 := (hN0 N hN (q.2.1 + 1) (Nat.succ_pos _) (hlen q)).2
    rw [le_div_iff₀ (by positivity)]
    push_cast at h2 ⊢
    have h3 : ∀ A B X : ℝ, A / η * B * X ≤ 1 → A * B * X ≤ η := by
      intro A B X h
      have : A / η * B * X = A * B * X / η := by ring
      rw [this, div_le_one hη] at h; exact h
    have h4 := h3 _ _ _ (by rw [mul_assoc] at h2; exact h2)
    refine le_trans (le_of_eq ?_) h4
    ring
  refine (union_bound P _ (fun q χ => ∃ x, V q x χ) ?_).trans
    ((Finset.sum_le_sum fun q _ => h1 q).trans ?_)
  · intro χ h
    push Not at h
    obtain ⟨c, l, hl0, hl, x, hx, hs, h⟩ := h
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    exact ⟨(c, ⟨l, Nat.lt_of_succ_le (Nat.le_floor hl)⟩), x, hx, hs, h⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (⌊log N⌋₊ : ℝ) ≤ log N + 1 := (Nat.floor_le hlog).trans (by linarith)
    calc _ ≤ (Fintype.card C : ℝ) * (log N + 1) * (η / (Fintype.card C * (log N + 1))) := by gcongr
      _ = η := by field_simp

end CubeTiling
