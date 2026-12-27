import Mathlib

/-!
# Regular sets of slots (Definition 4.1, Lemma 4.3)

A set of slots `{z, -1 - z}` of `ZMod M` is given by its indicator function `R`, which is symmetric
under `z ↦ -1 - z`. `Reg R r ω` says that `R` is regular of density `r` with all error terms at most
`ω`. `averages` is Lemma 4.3 with explicit constants.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M : ℕ} [NeZero M]

/-- The mean of a function on `ZMod M`. -/
noncomputable def avg (f : ZMod M → ℝ) : ℝ := (∑ z, f z) / M

theorem avg_add (f g : ZMod M → ℝ) : avg (fun z => f z + g z) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (f g : ZMod M → ℝ) : avg (fun z => f z - g z) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (c : ℝ) (f : ZMod M → ℝ) : avg (fun z => c * f z) = c * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_const (c : ℝ) : avg (fun _ : ZMod M => c) = c := by
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp [avg, ZMod.card]; field_simp

theorem avg_mono {f g : ZMod M → ℝ} (h : ∀ z, f z ≤ g z) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (Nat.cast_nonneg M)

theorem avg_sum {I : Type*} (s : Finset I) (f : I → ZMod M → ℝ) :
    avg (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]; rw [Finset.sum_comm, Finset.sum_div]

theorem abs_avg_le (f : ZMod M → ℝ) : |avg f| ≤ avg fun z => |f z| := by
  simp only [avg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg M)

theorem avg_abs_le_sqrt (f : ZMod M → ℝ) : (avg fun z => |f z|) ≤ √(avg fun z => f z ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod M))) (f := fun z => |f z|)
  simp only [sq_abs, Finset.card_univ, ZMod.card] at h
  simp only [avg, div_pow]
  rw [div_le_div_iff₀ (by positivity) hM]
  nlinarith

/-- `R` is (the indicator function of) a set of slots, regular of density `r` with error `ω`. -/
structure Reg (R : ZMod M → ℝ) (r ω : ℝ) : Prop where
  zero_one : ∀ z, R z = 0 ∨ R z = 1
  symm : ∀ z, R (-1 - z) = R z
  prod : ∀ S : Finset (ℕ × ZMod M), #S ≤ 8 → (∀ a ∈ S, a.1 = 1 ∨ a.1 = 2) →
    |avg (fun z => ∏ a ∈ S, R ((a.1 : ZMod M) * z + a.2)) - r ^ #S| ≤ ω
  fourier : ∀ χ : AddChar (ZMod M) ℂ, χ ≠ 1 → ‖∑ z, (R z : ℂ) * χ z‖ ≤ ω * M

variable {R : ZMod M → ℝ} {r ω : ℝ}

theorem Reg.translates (h : Reg R r ω) (B : Finset (ZMod M)) (hB : #B ≤ 8) :
    |avg (fun z => ∏ b ∈ B, R (z + b)) - r ^ #B| ≤ ω := by
  have := h.prod (B.image fun b => (1, b)) (Finset.card_image_le.trans hB) (by simp)
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)] at this
  simpa [Finset.prod_image] using this

theorem Reg.prod_mem (h : Reg R r ω) (B : Finset (ZMod M)) (z : ZMod M) :
    0 ≤ ∏ b ∈ B, R (z + b) ∧ ∏ b ∈ B, R (z + b) ≤ 1 := by
  have h01 : ∀ z, 0 ≤ R z ∧ R z ≤ 1 := fun z => by
    rcases h.zero_one z with h | h <;> rw [h] <;> norm_num
  exact ⟨Finset.prod_nonneg fun b _ => (h01 _).1,
    Finset.prod_le_one₀ (fun b _ => (h01 _).1) fun b _ => (h01 _).2⟩

/-- **Lemma 4.3.** Averages of centred products of translates of a regular set are small on average,
if no offset occurs too often. `K ≥ |I|` is the scale (the paper has `K = N`). -/
theorem averages {I : Type*} [DecidableEq I] (h : Reg R r ω) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (s : Finset I) (B : I → Finset (ZMod M)) (t : ℕ) (ht : t ≤ 4) (hB : ∀ i ∈ s, #(B i) = t)
    (α : I → ℝ) (hα : ∀ i, |α i| ≤ 1) {K κ : ℝ} (hK : 0 < K) (hs : (#s : ℝ) ≤ K)
    (hmult : ∀ g, (#(s.filter fun i => g ∈ B i) : ℝ) ≤ κ * K) :
    avg (fun w => |(∑ i ∈ s, α i * (∏ b ∈ B i, R (w + b) - r ^ t)) / K|) ≤ √(t * κ + 3 * ω) := by
  refine (avg_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  set c : I → ZMod M → ℝ := fun i w => ∏ b ∈ B i, R (w + b) - r ^ t with hc
  have hrt : 0 ≤ r ^ t ∧ r ^ t ≤ 1 := ⟨pow_nonneg hr0 t, pow_le_one₀ hr0 hr1⟩
  have hc1 : ∀ i w, |c i w| ≤ 1 := by
    intro i w
    have := h.prod_mem (B i) w
    rw [abs_le]; constructor <;> simp only [hc] <;> linarith [hrt.1, hrt.2]
  have hω : 0 ≤ ω := by simpa using (abs_nonneg _).trans (h.translates ∅ (by simp))
  have pair : ∀ i ∈ s, ∀ j ∈ s, |avg fun w => c i w * c j w| ≤
      3 * ω + ∑ b ∈ B i, if b ∈ B j then 1 else 0 := by
    intro i hi j hj
    by_cases hd : Disjoint (B i) (B j)
    · have e : ∀ w, c i w * c j w = (∏ b ∈ B i ∪ B j, R (w + b) - r ^ (2 * t))
          - r ^ t * (∏ b ∈ B i, R (w + b) - r ^ t) - r ^ t * (∏ b ∈ B j, R (w + b) - r ^ t) := by
        intro w; simp only [hc, Finset.prod_union hd]; ring
      have h2 := h.translates (B i ∪ B j) ((card_union_le _ _).trans (by
        rw [hB i hi, hB j hj]; omega))
      rw [card_union_of_disjoint hd, hB i hi, hB j hj, ← two_mul] at h2
      have hi' := h.translates (B i) (by rw [hB i hi]; omega)
      have hj' := h.translates (B j) (by rw [hB j hj]; omega)
      rw [hB i hi] at hi'; rw [hB j hj] at hj'
      have e' : (avg fun w => c i w * c j w) =
          (avg (fun w => ∏ b ∈ B i ∪ B j, R (w + b)) - r ^ (2 * t))
          - r ^ t * (avg (fun w => ∏ b ∈ B i, R (w + b)) - r ^ t)
          - r ^ t * (avg (fun w => ∏ b ∈ B j, R (w + b)) - r ^ t) := by
        simp only [e, avg_sub, avg_mul, avg_const]
      have hnn : (0 : ℝ) ≤ ∑ b ∈ B i, if b ∈ B j then 1 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [e']
      rw [abs_le] at h2 hi' hj' ⊢
      constructor <;> nlinarith [hrt.1, hrt.2]
    · obtain ⟨b, hb1, hb2⟩ := Finset.not_disjoint_iff.1 hd
      have h1 : (1 : ℝ) ≤ ∑ b ∈ B i, if b ∈ B j then 1 else 0 := by
        have := Finset.single_le_sum (f := fun b => if b ∈ B j then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hb1
        simpa [hb2] using this
      refine (abs_avg_le _).trans (((avg_mono (g := fun _ => 1) fun w => ?_).trans_eq
        (avg_const 1)).trans (by linarith))
      rw [abs_mul]
      exact mul_le_one₀ (hc1 i w) (abs_nonneg _) (hc1 j w)
  have expand : (avg fun w => ((∑ i ∈ s, α i * c i w) / K) ^ 2) =
      (∑ i ∈ s, ∑ j ∈ s, α i * α j * avg fun w => c i w * c j w) / K ^ 2 := by
    have : ∀ w, ((∑ i ∈ s, α i * c i w) / K) ^ 2 =
        (K ^ 2)⁻¹ * ∑ i ∈ s, ∑ j ∈ s, α i * α j * (c i w * c j w) := by
      intro w
      rw [div_pow, pow_two (∑ i ∈ s, _), Finset.sum_mul_sum, div_eq_inv_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [this, avg_mul, avg_sum]
    rw [div_eq_inv_mul]
  rw [expand, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ i ∈ s, ∑ j ∈ s, (3 * ω + ∑ b ∈ B i, if b ∈ B j then 1 else 0) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (pair i hi j hj)
        exact mul_le_one₀ (hα i) (abs_nonneg _) (hα j)
    _ = #s * (#s * (3 * ω)) + ∑ i ∈ s, ∑ b ∈ B i, (#(s.filter fun j => b ∈ B j) : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_filter]; push_cast; rfl
    _ ≤ #s * (#s * (3 * ω)) + ∑ i ∈ s, (t * (κ * K)) := by
        gcongr with i hi
        refine (Finset.sum_le_sum fun b _ => hmult b).trans ?_
        rw [Finset.sum_const, hB i hi, nsmul_eq_mul]
    _ ≤ (t * κ + 3 * ω) * K ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hs0 : (0 : ℝ) ≤ #s := Nat.cast_nonneg _
        have hκ : 0 ≤ (t : ℝ) * (κ * K) :=
          mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hmult 0))
        nlinarith [mul_le_mul hs hs hs0 hK.le, mul_le_mul_of_nonneg_right hs hκ,
          mul_le_mul_of_nonneg_right (mul_le_mul hs hs hs0 hK.le) (by positivity : 0 ≤ 3 * ω)]

end CubeTiling
