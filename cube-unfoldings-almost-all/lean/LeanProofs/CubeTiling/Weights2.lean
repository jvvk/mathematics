import LeanProofs.CubeTiling.Weights

/-!
# Exact fractional weights (Section 8, first half, concluded)
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

namespace Setting

variable {I R : ZMod M → ℝ} {r e : ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}
variable (S : Setting I R r e J A B) (hs : 20000 * e ≤ r ^ 8) (hJ : ∑ z, I z = 8 * #J)
include S hs

/-- The constant weight. -/
noncomputable def cw (_ : Setting I R r e J A B) : ℝ := 1 / (M ^ 2 * r ^ 4)

theorem num : 0 < S.cw ∧ S.cw * (M ^ 2 * r ^ 4) = 1 ∧ 0 < e / r ^ 8 ∧ e / r ^ 8 ≤ 1 / 20000 ∧
    S.cw * (e * M * M) ≤ e / r ^ 8 ∧ S.cw * (S.cw * (M * M * (e * M * M))) = e / r ^ 8 ∧
    e / r ≤ e / r ^ 8 ∧ S.cw * M ^ 2 ≤ 1 / r ^ 4 := by
  have hM := S.Mpos
  have hr := S.r0
  have he := S.e0
  unfold cw
  refine ⟨by positivity, by field_simp, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have : 1 / ((M : ℝ) ^ 2 * r ^ 4) * (e * M * M) = e / r ^ 4 := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left he.le (by positivity)
      (pow_le_pow_of_le_one hr.le S.r1 (by norm_num))
  · field_simp
  · refine div_le_div_of_nonneg_left he.le (by positivity) ?_
    simpa using pow_le_pow_of_le_one hr.le S.r1 (show 1 ≤ 8 by norm_num)
  · apply le_of_eq; field_simp

theorem om (i : Fin m) :
    |S.cw * #(opts I (A i) (B i)) - 1| ≤ 12 * (e / r ^ 8) ∧
    (1 : ℝ) / 2 ≤ S.cw * #(opts I (A i) (B i)) ∧ (0 : ℝ) < #(opts I (A i) (B i)) := by
  obtain ⟨c0, c1, D0, D1, cY, -, -, -⟩ := S.num hs
  have h := S.card_opts i
  have h1 : |S.cw * #(opts I (A i) (B i)) - 1| ≤ 12 * (e / r ^ 8) := by
    rw [← c1, ← mul_sub, abs_mul, abs_of_pos c0]
    calc _ ≤ S.cw * (12 * (e * M * M)) := mul_le_mul_of_nonneg_left h c0.le
      _ ≤ _ := by linarith
  have h2 : (1 : ℝ) / 2 ≤ S.cw * #(opts I (A i) (B i)) := by
    have := (abs_le.1 h1).1; linarith
  refine ⟨h1, h2, ?_⟩
  by_contra hcon
  have : (#(opts I (A i) (B i)) : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
  rw [this] at h2; norm_num at h2

include hJ

theorem nu : |8 * (S.cw * (#J * M * r ^ 3)) - 1| ≤ 2 * (e / r ^ 8) := by
  obtain ⟨c0, c1, D0, D1, cY, -, er, -⟩ := S.num hs
  have hM := S.Mpos
  have hr := S.r0
  have a1 : |∑ z, R z - M * r| ≤ e ^ 2 * M := by
    have := S.reg.translates {0} (by simp)
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one, add_zero, avg, ZMod.card] at this
    have h2 : ∑ z, R z - M * r = M * ((∑ z, R z) / M - r) := by field_simp
    rw [h2, abs_mul, abs_of_pos hM, mul_comm]
    exact mul_le_mul_of_nonneg_right this hM.le
  have a2 : |∑ z, R z - ∑ z, I z| ≤ e * M := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans S.close
  have a3 : |8 * (#J : ℝ) - M * r| ≤ 2 * e * M := by
    rw [hJ] at a2
    have h2 : e ^ 2 * M ≤ e * M := by
      apply mul_le_mul_of_nonneg_right _ hM.le; nlinarith [S.e0, S.e1]
    rw [abs_le] at *; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have a4 : 8 * (S.cw * (#J * M * r ^ 3)) - 1 = (8 * (#J : ℝ) - M * r) / (M * r) := by
    unfold cw; field_simp
  rw [a4, abs_div, abs_of_pos (mul_pos hM hr), div_le_iff₀ (mul_pos hM hr)]
  refine a3.trans ?_
  calc 2 * e * M = 2 * (e / r) * (M * r) := by field_simp
    _ ≤ _ := by gcongr

/-- Main estimate: `Λ` is within `3/4` of the identity. -/
theorem contract {f : ZMod M → ℝ} (hfV : f ∈ slotFun I) (hf : ∀ w, |f w| ≤ 1) (z : ZMod M) :
    |Lam I J A B S.cw f z - f z| ≤ 3 / 4 := by
  obtain ⟨hfs, hfI, hf0⟩ := hfV
  obtain ⟨c0, c1, D0, D1, cY, cc, -, -⟩ := S.num hs
  have hν := S.nu hs hJ
  have hM := S.Mpos
  set Y := e * M * M with hY
  set N0 := (#J : ℝ) * M * r ^ 3 with hN0
  have hN : 0 ≤ N0 := mul_nonneg (by positivity) (pow_nonneg S.r0.le _)
  have hY0 : 0 < Y := S.unit_facts.1
  let X : Fin 4 → Fin 4 → ZMod M → ℝ := fun k j ζ =>
    ∑ i ∈ J, T I (A i) (B i) k ζ (fun o => f (lab (A i) (B i) j o))
  have same : ∀ k ζ, |X k k ζ - f ζ * N0| ≤ 14 * Y := by
    intro k ζ
    have h1 : X k k ζ = f ζ * ∑ i ∈ J, T I (A i) (B i) k ζ fun _ => 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← T_mul]; unfold T
      refine Finset.sum_congr rfl fun o _ => ?_
      split_ifs with h
      · show f (lab (A i) (B i) k o) = f ζ * 1
        rw [h, mul_one]
      · rfl
    have h2 : X k k ζ - f ζ * N0 =
        f ζ * (∑ i ∈ J, T I (A i) (B i) k ζ (fun _ => 1) - I ζ * N0) := by
      rw [h1]; linear_combination N0 * hfI ζ
    rw [h2, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf ζ)).trans (S.load k ζ)
  have triv : ∀ k j ζ, |X k j ζ| ≤ N0 + 14 * Y := by
    intro k j ζ
    calc _ ≤ ∑ i ∈ J, T I (A i) (B i) k ζ (fun _ => 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            simpa using T_abs_le (I := I) (A := A i) (B := B i) k ζ (C := 1) fun o => hf (lab (A i) (B i) j o))
      _ ≤ I ζ * N0 + 14 * Y := by linarith [(abs_le.1 (S.load k ζ)).2]
      _ ≤ _ := by linarith [mul_le_of_le_one_left hN (S.I_mem ζ).2]
  have canc := fun k j a b c ζ => S.cancel2 hf hf0 hfI hfs k j a b c ζ
  have all : ∀ ζ, |∑ k, ∑ j, X k j ζ - 4 * (f ζ * N0)| ≤ 204 * Y + 2 * N0 := by
    intro ζ
    have s0 := abs_le.1 (same 0 ζ); have s1 := abs_le.1 (same 1 ζ)
    have s2 := abs_le.1 (same 2 ζ); have s3 := abs_le.1 (same 3 ζ)
    have t1 := abs_le.1 (triv 0 1 ζ); have t2 := abs_le.1 (triv 1 0 ζ)
    have c1 := abs_le.1 (canc 0 2 (by decide) (by decide) (by decide) ζ)
    have c2 := abs_le.1 (canc 0 3 (by decide) (by decide) (by decide) ζ)
    have c3 := abs_le.1 (canc 1 2 (by decide) (by decide) (by decide) ζ)
    have c4 := abs_le.1 (canc 1 3 (by decide) (by decide) (by decide) ζ)
    have c5 := abs_le.1 (canc 2 0 (by decide) (by decide) (by decide) ζ)
    have c6 := abs_le.1 (canc 2 1 (by decide) (by decide) (by decide) ζ)
    have c7 := abs_le.1 (canc 2 3 (by decide) (by decide) (by decide) ζ)
    have c8 := abs_le.1 (canc 3 0 (by decide) (by decide) (by decide) ζ)
    have c9 := abs_le.1 (canc 3 1 (by decide) (by decide) (by decide) ζ)
    have c10 := abs_le.1 (canc 3 2 (by decide) (by decide) (by decide) ζ)
    simp only [Fin.sum_univ_four]
    simp only [X] at *
    rw [abs_le]
    constructor
    · linarith [s0.1, s1.1, s2.1, s3.1, t1.1, t2.1, c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1, c8.1,
        c9.1, c10.1]
    · linarith [s0.2, s1.2, s2.2, s3.2, t1.2, t2.2, c1.2, c2.2, c3.2, c4.2, c5.2, c6.2, c7.2, c8.2,
        c9.2, c10.2]
  have hμ : ∑ i ∈ J, |mu I (A i) (B i) f * L I (A i) (B i) z fun _ => 1| ≤
      960 * (S.cw * (M * M * Y)) := by
    have h1 : ∀ i, |mu I (A i) (B i) f| ≤
        2 * S.cw * ∑ k, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) k o)| := by
      intro i
      obtain ⟨-, w1, w2⟩ := S.om hs i
      unfold mu tot
      rw [abs_div, abs_of_pos w2, div_le_iff₀ w2, Finset.sum_comm]
      have h2 := Finset.abs_sum_le_sum_abs
        (fun k => ∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) k o)) univ
      have h3 : 0 ≤ ∑ k, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) k o)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    calc _ ≤ ∑ i ∈ J, 2 * S.cw * (∑ k, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) k o)|) *
          (8 * M) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 := L_one_mem (A := A i) (B := B i) S.Isymm z
          rw [abs_mul, abs_of_nonneg h2.1]
          exact mul_le_mul (h1 i) h2.2 h2.1 (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      _ = 2 * S.cw * (8 * M) *
          ∑ k, ∑ i ∈ J, |∑ o ∈ opts I (A i) (B i), f (lab (A i) (B i) k o)| := by
          rw [Finset.sum_comm (s := univ), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 * S.cw * (8 * M) * ∑ _k : Fin 4, 15 * Y * M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
            S.cancel1 hf hf0 hfI hfs k) (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hLam : Lam I J A B S.cw f z = S.cw * ((∑ k, ∑ j, X k j z + ∑ k, ∑ j, X k j (-1 - z)) -
      ∑ i ∈ J, mu I (A i) (B i) f * L I (A i) (B i) z fun _ => 1) := by
    change S.cw * _ = _
    congr 1
    have h1 : ∀ i, (L I (A i) (B i) z fun o => tot (A i) (B i) f o + -mu I (A i) (B i) f) =
        (∑ k, ∑ j, T I (A i) (B i) k z (fun o => f (lab (A i) (B i) j o)) +
         ∑ k, ∑ j, T I (A i) (B i) k (-1 - z) (fun o => f (lab (A i) (B i) j o))) -
        mu I (A i) (B i) f * L I (A i) (B i) z fun _ => 1 := by
      intro i
      rw [L_add, L_const, neg_mul, ← sub_eq_add_neg]
      congr 1
      unfold L tot
      simp only [T_sum, Finset.sum_add_distrib]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1 <;>
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
  have a1 := all z
  have a2 := all (-1 - z)
  rw [hfs] at a2
  have a3 := (Finset.abs_sum_le_sum_abs _ _).trans hμ
  have b1 : |Lam I J A B S.cw f z - f z * (8 * (S.cw * N0))| ≤
      S.cw * (408 * Y + 4 * N0 + 960 * (S.cw * (M * M * Y))) := by
    have : Lam I J A B S.cw f z - f z * (8 * (S.cw * N0)) =
        S.cw * ((∑ k, ∑ j, X k j z - 4 * (f z * N0)) +
          (∑ k, ∑ j, X k j (-1 - z) - 4 * (f z * N0)) -
          ∑ i ∈ J, mu I (A i) (B i) f * L I (A i) (B i) z fun _ => 1) := by rw [hLam]; ring
    rw [this, abs_mul, abs_of_pos c0]
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have b2 : |f z * (8 * (S.cw * N0) - 1)| ≤ 2 * (e / r ^ 8) := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hf z)).trans hν
  have b3 : S.cw * (408 * Y + 4 * N0 + 960 * (S.cw * (M * M * Y))) ≤
      408 * (e / r ^ 8) + 4 * (S.cw * N0) + 960 * (e / r ^ 8) := by
    have : S.cw * (408 * Y + 4 * N0 + 960 * (S.cw * (M * M * Y))) =
        408 * (S.cw * Y) + 4 * (S.cw * N0) + 960 * (S.cw * (S.cw * (M * M * Y))) := by ring
    rw [this, cc]; linarith
  have b4 := (abs_le.1 hν).2
  have b5 := abs_le.1 (b1.trans b3)
  have b6 := abs_le.1 b2
  rw [abs_le]
  constructor <;> linarith [b5.1, b5.2, b6.1, b6.2]

/-- The uniform loads are nearly one. -/
theorem base (z : ZMod M) :
    |∑ i ∈ J, (1 / (#(opts I (A i) (B i)) : ℝ)) * L I (A i) (B i) z (fun _ => 1) - I z| ≤
      1 / 64 := by
  obtain ⟨c0, c1, D0, D1, cY, cc, -, -⟩ := S.num hs
  have hν := S.nu hs hJ
  have hM := S.Mpos
  set Y := e * M * M with hY
  set N0 := (#J : ℝ) * M * r ^ 3 with hN0
  have hN : 0 ≤ N0 := mul_nonneg (by positivity) (pow_nonneg S.r0.le _)
  have hY0 : 0 < Y := S.unit_facts.1
  have h1 : |∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) - I z * (8 * N0)| ≤ 112 * Y := by
    have e1 : ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) - I z * (8 * N0) =
        ∑ k : Fin 4, ((∑ i ∈ J, T I (A i) (B i) k z (fun _ => 1) - I z * N0) +
          (∑ i ∈ J, T I (A i) (B i) k (-1 - z) (fun _ => 1) - I (-1 - z) * N0)) := by
      unfold L
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, S.Isymm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (28 * Y)
      fun k _ => ?_).trans ?_)
    · exact (abs_add_le _ _).trans ((add_le_add (S.load k z) (S.load k _)).trans_eq (by ring))
    · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith
  have hS : 0 ≤ ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) :=
    Finset.sum_nonneg fun i _ => (L_one_mem S.Isymm z).1
  have h2 : |∑ i ∈ J, (1 / (#(opts I (A i) (B i)) : ℝ) - S.cw) * L I (A i) (B i) z (fun _ => 1)| ≤
      24 * (e / r ^ 8) * (S.cw * ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨w0, w1, w2⟩ := S.om hs i
    rw [abs_mul, abs_of_nonneg (L_one_mem S.Isymm z).1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (L_one_mem S.Isymm z).1
    have : 1 / (#(opts I (A i) (B i)) : ℝ) - S.cw =
        -(S.cw * #(opts I (A i) (B i)) - 1) / #(opts I (A i) (B i)) := by field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos w2, div_le_iff₀ w2]
    nlinarith
  have h3 : |S.cw * ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) - I z * (8 * (S.cw * N0))| ≤
      112 * (e / r ^ 8) := by
    have : S.cw * ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) - I z * (8 * (S.cw * N0)) =
        S.cw * (∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) - I z * (8 * N0)) := by ring
    rw [this, abs_mul, abs_of_pos c0]
    calc _ ≤ S.cw * (112 * Y) := mul_le_mul_of_nonneg_left h1 c0.le
      _ ≤ _ := by linarith
  have h4 : |I z * (8 * (S.cw * N0) - 1)| ≤ 2 * (e / r ^ 8) := by
    rw [abs_mul, abs_of_nonneg (S.I_mem z).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (S.I_mem z).2).trans hν
  have h5 : S.cw * ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) ≤ 2 := by
    have := (abs_le.1 h3).2; have := (abs_le.1 h4).2; linarith [(S.I_mem z).2]
  have h6 := h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have e2 : ∑ i ∈ J, (1 / (#(opts I (A i) (B i)) : ℝ) - S.cw) * L I (A i) (B i) z (fun _ => 1) =
      ∑ i ∈ J, (1 / (#(opts I (A i) (B i)) : ℝ)) * L I (A i) (B i) z (fun _ => 1) -
        S.cw * ∑ i ∈ J, L I (A i) (B i) z (fun _ => 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2] at h6
  rw [abs_le] at h3 h4 h6 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h6.1, h6.2]

/-- **Exact weights.** Each group has total weight one, and each slot of `I` has load exactly one. -/
theorem exact_weights : ∃ w : Fin m → ZMod M × ZMod M → ℝ,
    (∀ i, ∀ o ∈ opts I (A i) (B i), 0 ≤ w i o ∧ w i o ≤ 3 * S.cw) ∧
    (∀ i, ∑ o ∈ opts I (A i) (B i), w i o = 1) ∧
    ∀ z, ∑ i ∈ J, L I (A i) (B i) z (w i) = I z := by
  obtain ⟨c0, c1, D0, D1, cY, cc, -, -⟩ := S.num hs
  let h : ZMod M → ℝ := fun z =>
    I z - ∑ i ∈ J, (1 / (#(opts I (A i) (B i)) : ℝ)) * L I (A i) (B i) z (fun _ => 1)
  have hw : ∀ i, (#(opts I (A i) (B i)) : ℝ) ≠ 0 := fun i => (S.om hs i).2.2.ne'
  have hh : h ∈ slotFun I := by
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · simp only [h, L_symm, S.Isymm]
    · rcases S.I01 z with h0 | h0
      · simp only [h, L_off S.Isymm h0, h0]; simp
      · rw [h0, mul_one]
    · simp only [h, Finset.sum_sub_distrib]
      rw [hJ, Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_L, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun i _ => show 1 / (#(opts I (A i) (B i)) : ℝ) *
        (8 * #(opts I (A i) (B i))) = 8 by have := hw i; field_simp]
      simp; ring
  have hV : ∀ f ∈ slotFun I, Lam I J A B S.cw f ∈ slotFun I := by
    intro f _
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · change S.cw * _ = S.cw * _; simp only [L_symm]
    · change S.cw * _ * I z = S.cw * _
      rcases S.I01 z with h0 | h0
      · simp only [L_off S.Isymm h0]; simp
      · rw [h0, mul_one]
    · change ∑ z, S.cw * _ = 0
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [sum_L]
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold mu
      have := hw i
      field_simp; ring
  obtain ⟨f, hfV, hf1, hf2⟩ := solve_near_id (slotFun I) (Lam I J A B S.cw) hV
    (fun f hfV hf z => S.contract hs hJ hfV hf z) h hh (by norm_num : (0 : ℝ) ≤ 1 / 64)
    fun z => by rw [abs_sub_comm]; exact S.base hs hJ z
  refine ⟨fun i o => 1 / (#(opts I (A i) (B i)) : ℝ) +
    S.cw * (tot (A i) (B i) f o + -mu I (A i) (B i) f), fun i o _ => ?_, fun i => ?_, fun z => ?_⟩
  · obtain ⟨w0, w1, w2⟩ := S.om hs i
    have t1 : ∀ o, |tot (A i) (B i) f o| ≤ 1 / 4 := fun o => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun k _ => hf2 _).trans ?_)
      simp; norm_num
    have t2 : |mu I (A i) (B i) f| ≤ 1 / 4 := by
      unfold mu
      rw [abs_div, abs_of_pos w2, div_le_iff₀ w2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun o _ => t1 o).trans ?_)
      rw [nsmul_eq_mul, mul_comm]
    have t3 := abs_le.1 (t1 o)
    have t4 := abs_le.1 t2
    have u1 : S.cw / 2 ≤ 1 / (#(opts I (A i) (B i)) : ℝ) := by
      rw [le_div_iff₀ w2]; have := (abs_le.1 w0).2; linarith
    have u2 : 1 / (#(opts I (A i) (B i)) : ℝ) ≤ 2 * S.cw := by
      rw [div_le_iff₀ w2]; linarith
    constructor <;> nlinarith [t3.1, t3.2, t4.1, t4.2]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold mu
    have := hw i
    field_simp; ring
  · have h2 : Lam I J A B S.cw f z = h z := by rw [hf1]
    change S.cw * _ = _ at h2
    simp only [L_add z (fun _ => 1 / (#(opts I (A _) (B _)) : ℝ)), L_const z (1 / _)]
    rw [Finset.sum_add_distrib]
    have h3 : ∀ i, L I (A i) (B i) z (fun o => S.cw * (tot (A i) (B i) f o + -mu I (A i) (B i) f)) =
      S.cw * L I (A i) (B i) z (fun o => tot (A i) (B i) f o + -mu I (A i) (B i) f) := fun i =>
      L_mul z _ _
    simp only [h3]
    rw [← Finset.mul_sum, h2]
    simp only [h]; ring

end Setting

end CubeTiling
