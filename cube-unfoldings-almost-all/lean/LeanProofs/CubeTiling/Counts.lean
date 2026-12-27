import LeanProofs.CubeTiling.Slices

/-!
# Counting the ways to place a group (Section 7), unnormalised

All errors are explicit multiples of one small parameter `e`. `J` is the set of groups, `I` the
indicator of the slots that are to be filled, `R` a regular set close to it.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

/-- The situation of Section 7 with one error parameter `e`. -/
structure Setting (I R : ZMod M → ℝ) (r e : ℝ) (J : Finset (Fin m)) (A B : Fin m → ZMod M) :
    Prop where
  r0 : 0 < r
  r1 : r ≤ 1
  e0 : 0 < e
  e1 : e ≤ 1
  reg : Reg R r (e ^ 2)
  I01 : ∀ z, I z = 0 ∨ I z = 1
  Isymm : ∀ z, I (-1 - z) = I z
  close : ∑ z, |R z - I z| ≤ e * M
  Ane : ∀ i, A i ≠ -1
  multA : ∀ g, (#(J.filter fun i => A i = g) : ℝ) ≤ e ^ 2 * M
  multB : ∀ g, (#(J.filter fun i => B i = g) : ℝ) ≤ e ^ 2 * M
  multAB : ∀ g, (#(J.filter fun i => A i + B i = g) : ℝ) ≤ e ^ 2 * M
  avgA : ∀ z, |∑ i ∈ J, I (A i - z) - #J * r| ≤ e * M
  Jle : (#J : ℝ) ≤ M
  big : 12 ≤ e * M

namespace Setting

variable {I R : ZMod M → ℝ} {r e : ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}

theorem dual (S : Setting I R r e J A B) :
    Setting I R r e J A (fun i => CubeTiling.dual (A i) (B i)) where
  r0 := S.r0
  r1 := S.r1
  e0 := S.e0
  e1 := S.e1
  reg := S.reg
  I01 := S.I01
  Isymm := S.Isymm
  close := S.close
  Ane := S.Ane
  multA := S.multA
  multB g := by
    have := S.multAB (-2 - g)
    rwa [Finset.filter_congr (q := fun i => CubeTiling.dual (A i) (B i) = g) fun i _ => ?_] at this
    unfold CubeTiling.dual
    constructor <;> intro h <;> linear_combination -h
  multAB g := by
    have := S.multB (-2 - g)
    rwa [Finset.filter_congr (q := fun i => A i + CubeTiling.dual (A i) (B i) = g) fun i _ => ?_] at this
    unfold CubeTiling.dual
    constructor <;> intro h <;> linear_combination -h
  avgA := S.avgA
  Jle := S.Jle
  big := S.big

variable (S : Setting I R r e J A B)
include S

theorem Mpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))

theorem I_mem (z : ZMod M) : 0 ≤ I z ∧ I z ≤ 1 := by
  rcases S.I01 z with h | h <;> rw [h] <;> norm_num

theorem R_mem (z : ZMod M) : 0 ≤ R z ∧ R z ≤ 1 := by
  rcases S.reg.zero_one z with h | h <;> rw [h] <;> norm_num

theorem prodI_mem (O : Finset (ZMod M)) (w : ZMod M) :
    0 ≤ ∏ b ∈ O, I (w + b) ∧ ∏ b ∈ O, I (w + b) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (S.I_mem _).1,
    Finset.prod_le_one₀ (fun _ _ => (S.I_mem _).1) fun _ _ => (S.I_mem _).2⟩

theorem prodR_mem (O : Finset (ZMod M)) (w : ZMod M) :
    0 ≤ ∏ b ∈ O, R (w + b) ∧ ∏ b ∈ O, R (w + b) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (S.R_mem _).1,
    Finset.prod_le_one₀ (fun _ _ => (S.R_mem _).1) fun _ _ => (S.R_mem _).2⟩

/-- Replacing `R` by `I` in a product of translates. -/
theorem prod_close (O : Finset (ZMod M)) :
    ∑ w, |∏ b ∈ O, R (w + b) - ∏ b ∈ O, I (w + b)| ≤ #O * (e * M) := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | @insert b O hb ih =>
    calc _ ≤ ∑ w, (|R (w + b) - I (w + b)| + |∏ b ∈ O, R (w + b) - ∏ b ∈ O, I (w + b)|) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.prod_insert hb, Finset.prod_insert hb]
          have e : R (w + b) * ∏ b ∈ O, R (w + b) - I (w + b) * ∏ b ∈ O, I (w + b) =
              (R (w + b) - I (w + b)) * ∏ b ∈ O, R (w + b) +
              I (w + b) * (∏ b ∈ O, R (w + b) - ∏ b ∈ O, I (w + b)) := by ring
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (S.prodR_mem O w).1]
            exact mul_le_of_le_one_right (abs_nonneg _) (S.prodR_mem O w).2
          · rw [abs_mul, abs_of_nonneg (S.I_mem _).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (S.I_mem _).2
      _ ≤ e * M + #O * (e * M) := by
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ih
          exact (Equiv.sum_comp (Equiv.addRight b) fun w => |R w - I w|).trans_le S.close
      _ = _ := by rw [Finset.card_insert_of_notMem hb]; push_cast; ring

/-- The count of `w` with all `w + b`, `b ∈ O`, in the set `I`. -/
theorem count (O : Finset (ZMod M)) (hO : #O ≤ 8) :
    |∑ w, ∏ b ∈ O, I (w + b) - M * r ^ #O| ≤ (#O + 1) * (e * M) := by
  have h1 := S.reg.translates O hO
  have hM := S.Mpos
  have h2 := S.prod_close O
  have h3 : |∑ w, ∏ b ∈ O, R (w + b) - M * r ^ #O| ≤ e * M := by
    have : ∑ w, ∏ b ∈ O, R (w + b) - M * r ^ #O =
        M * (avg (fun w => ∏ b ∈ O, R (w + b)) - r ^ #O) := by
      unfold avg; field_simp
    rw [this, abs_mul, abs_of_pos hM, mul_comm]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) hM.le
    nlinarith [S.e0, S.e1]
  have h4 : |∑ w, ∏ b ∈ O, R (w + b) - ∑ w, ∏ b ∈ O, I (w + b)| ≤ #O * (e * M) := by
    rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans h2
  rw [abs_le] at *
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem count2 {b : ZMod M} (hb : b ≠ 0) :
    |∑ w, I w * I (w + b) - M * r ^ 2| ≤ 3 * (e * M) := by
  have h : #({0, b} : Finset (ZMod M)) = 2 := Finset.card_pair hb.symm
  have := S.count {0, b} (by rw [h]; norm_num)
  rw [h] at this
  simp only [Finset.prod_pair hb.symm, add_zero] at this
  norm_num at this; exact this

theorem count3 {b c : ZMod M} (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    |∑ w, I w * (I (w + b) * I (w + c)) - M * r ^ 3| ≤ 4 * (e * M) := by
  classical
  have h0 : (0 : ZMod M) ∉ ({b, c} : Finset (ZMod M)) := by simp [hb.symm, hc.symm]
  have h : #(insert 0 ({b, c} : Finset (ZMod M))) = 3 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_pair hbc]
  have := S.count (insert 0 {b, c}) (by rw [h]; norm_num)
  rw [h] at this
  simp only [Finset.prod_insert h0, Finset.prod_pair hbc, add_zero] at this
  norm_num at this; exact this

/-- The cancellation behind Lemma 7.2: a function with sum zero is nearly orthogonal to signed sums
of products of translates. -/
theorem cancel_core (f : ZMod M → ℝ) (hf : ∀ w, |f w| ≤ 1) (hf0 : ∑ w, f w = 0)
    (s : Finset (Fin m)) (hs : s ⊆ J) (O : Fin m → Finset (ZMod M)) (t : ℕ) (ht : t ≤ 2)
    (hO : ∀ i ∈ s, #(O i) = t) (hmult : ∀ g, (#(s.filter fun i => g ∈ O i) : ℝ) ≤ 2 * e ^ 2 * M)
    (α : Fin m → ℝ) (hα : ∀ i, |α i| ≤ 1) :
    |∑ i ∈ s, α i * ∑ w, f w * ∏ b ∈ O i, I (w + b)| ≤ 5 * (e * M * M) := by
  have hM := S.Mpos
  have hsM : (#s : ℝ) ≤ M := le_trans (by exact_mod_cast Finset.card_le_card hs) S.Jle
  have ht' : (t : ℝ) ≤ 2 := by exact_mod_cast ht
  have h1 := averages S.reg S.r0.le S.r1 s O t (by omega) hO α hα hM hsM hmult
  have h2 : √(t * (2 * e ^ 2) + 3 * e ^ 2) ≤ 3 * e := by
    rw [Real.sqrt_le_left (by linarith [S.e0])]
    nlinarith [S.e0, sq_nonneg e]
  have h3 : |∑ i ∈ s, α i * ∑ w, f w * (∏ b ∈ O i, R (w + b) - r ^ t)| ≤ 3 * (e * M * M) := by
    have e1 : ∑ i ∈ s, α i * ∑ w, f w * (∏ b ∈ O i, R (w + b) - r ^ t) =
        ∑ w, f w * ∑ i ∈ s, α i * (∏ b ∈ O i, R (w + b) - r ^ t) := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    calc _ ≤ ∑ w, |∑ i ∈ s, α i * (∏ b ∈ O i, R (w + b) - r ^ t)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf w)
      _ = M * M * avg (fun w => |(∑ i ∈ s, α i * (∏ b ∈ O i, R (w + b) - r ^ t)) / M|) := by
          simp only [avg, abs_div, Nat.abs_cast, ← Finset.sum_div]; field_simp
      _ ≤ M * M * (3 * e) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by ring
  have h4 : |∑ i ∈ s, α i * ∑ w, f w * (∏ b ∈ O i, R (w + b) - ∏ b ∈ O i, I (w + b))| ≤
      2 * (e * M * M) := by
    calc _ ≤ ∑ i ∈ s, (t : ℝ) * (e * M) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hα i)).trans ?_
          rw [← hO i hi]
          refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_))
            (S.prod_close (O i))
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf w)
      _ = #s * (t * (e * M)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (2 * (e * M)) := by
          have := S.e0
          gcongr
      _ = _ := by ring
  have h5 : ∑ i ∈ s, α i * ∑ w, f w * ∏ b ∈ O i, I (w + b) =
      ∑ i ∈ s, α i * ∑ w, f w * (∏ b ∈ O i, R (w + b) - r ^ t) -
      ∑ i ∈ s, α i * ∑ w, f w * (∏ b ∈ O i, R (w + b) - ∏ b ∈ O i, I (w + b)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hf0]; ring
  rw [h5]
  refine (abs_sub _ _).trans ?_
  linarith

end Setting

end CubeTiling
