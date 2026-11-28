import Mathlib

/-!
# Stanley's Problems 236–237: the size recursion of Lemma 4 for signed classes and pairs

Lemma 4 gives, for a class of atoms with cyclic weights `α`, the recursion `n a(n) = ∑_{m=1}^{n} m α(m) a(n-m)` for
its word counts `a` (`Rec a α N`, up to size `N`). In terms of the series `A = ∑ a(n) X^n` and the marking operator
`Dop = X d/dX` (one marked unit of size), it reads `Dop A = Dop(∑ α(m) X^m) · A`.

* `rec_unique`: the cyclic weights determine the counts (`a(0) = 1`).
* `rec_conv`: **pairs**. A set of cycles in two colours is a pair of sets of cycles, one of each colour, and the marked
  unit of size lies in one of them (`Dop_mul`); so the counts of pairs, `∑_j a(j) b(n-j)`, satisfy the recursion with
  the cyclic weights `α + β`.
* `rec_sign`: the sign `(-1)^size` multiplies counts and cyclic weights by `(-1)^n`.
-/

namespace Slit236

open PowerSeries Finset

/-- Marking one unit of size: `X d/dX`. -/
noncomputable def Dop (F : PowerSeries ℚ) : PowerSeries ℚ := mk fun n => (n : ℚ) * coeff n F

/-- Agreement of coefficients up to `N`. -/
def EqUpTo (N : ℕ) (F G : PowerSeries ℚ) : Prop := ∀ n ≤ N, coeff n F = coeff n G

lemma coeff_Dop (F : PowerSeries ℚ) (n : ℕ) : coeff n (Dop F) = n * coeff n F := by rw [Dop, coeff_mk]

lemma equpto_mul {N : ℕ} {F F' G G' : PowerSeries ℚ} (h1 : EqUpTo N F F') (h2 : EqUpTo N G G') :
    EqUpTo N (F * G) (F' * G') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

lemma equpto_add {N : ℕ} {F F' G G' : PowerSeries ℚ} (h1 : EqUpTo N F F') (h2 : EqUpTo N G G') :
    EqUpTo N (F + G) (F' + G') := by
  intro n hn; rw [map_add, map_add, h1 n hn, h2 n hn]

lemma equpto_refl (N : ℕ) (F : PowerSeries ℚ) : EqUpTo N F F := fun _ _ => rfl

lemma equpto_trans {N : ℕ} {F G H : PowerSeries ℚ} (h1 : EqUpTo N F G) (h2 : EqUpTo N G H) : EqUpTo N F H :=
  fun n hn => (h1 n hn).trans (h2 n hn)

lemma equpto_of_eq {N : ℕ} {F G : PowerSeries ℚ} (h : F = G) : EqUpTo N F G := by rw [h]; exact equpto_refl N G

/-- The marked unit lies in one factor. -/
lemma Dop_mul (F G : PowerSeries ℚ) : Dop (F * G) = Dop F * G + F * Dop G := by
  ext n
  rw [coeff_Dop, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_Dop, coeff_Dop]
  have : (n : ℚ) = p.1 + p.2 := by rw [← hp]; push_cast; ring
  rw [this]; ring

lemma Dop_add (F G : PowerSeries ℚ) : Dop (F + G) = Dop F + Dop G := by
  ext n; simp only [coeff_Dop, map_add]; ring

/-- The size recursion up to `N`. -/
def Rec (a α : ℕ → ℚ) (N : ℕ) : Prop := a 0 = 1 ∧ EqUpTo N (Dop (mk a)) (Dop (mk α) * mk a)

lemma coeff_Dop_mul_mk (a α : ℕ → ℚ) (n : ℕ) :
    coeff n (Dop (mk α) * mk a) = ∑ m ∈ range n, ((m + 1 : ℕ) : ℚ) * α (m + 1) * a (n - 1 - m) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Dop (mk α)) * coeff j (mk a)),
    Finset.sum_range_succ']
  simp only [coeff_Dop, coeff_mk, Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show n - (m + 1) = n - 1 - m by omega]

/-- **Lemma 4's recursion in coefficient form.** -/
lemma rec_iff (a α : ℕ → ℚ) (N : ℕ) : Rec a α N ↔ a 0 = 1 ∧
    ∀ n ≤ N, (n : ℚ) * a n = ∑ m ∈ range n, ((m + 1 : ℕ) : ℚ) * α (m + 1) * a (n - 1 - m) := by
  unfold Rec EqUpTo
  simp only [coeff_Dop, coeff_mk, coeff_Dop_mul_mk]

/-- **The cyclic weights determine the counts.** -/
theorem rec_unique {a b α β : ℕ → ℚ} {N : ℕ} (ha : Rec a α N) (hb : Rec b β N)
    (hαβ : ∀ m, 1 ≤ m → m ≤ N → α m = β m) : ∀ n ≤ N, a n = b n := by
  rw [rec_iff] at ha hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [ha.1, hb.1]
  · have h1 := ha.2 n hn
    have h2 := hb.2 n hn
    have hs : ∑ m ∈ range n, ((m + 1 : ℕ) : ℚ) * α (m + 1) * a (n - 1 - m) =
        ∑ m ∈ range n, ((m + 1 : ℕ) : ℚ) * β (m + 1) * b (n - 1 - m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [hαβ (m + 1) (by omega) (by omega), ih (n - 1 - m) (by omega) (by omega)]
    rw [← h1, ← h2] at hs
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
    exact mul_left_cancel₀ this hs

lemma mk_conv (a b : ℕ → ℚ) : mk (fun n => ∑ j ∈ range (n + 1), a j * b (n - j)) = mk a * mk b := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk a) * coeff j (mk b))]
  simp only [coeff_mk]

/-- **Pairs**: the convolution satisfies the recursion with the summed cyclic weights. -/
theorem rec_conv {a b α β : ℕ → ℚ} {N : ℕ} (ha : Rec a α N) (hb : Rec b β N) :
    Rec (fun n => ∑ j ∈ range (n + 1), a j * b (n - j)) (fun m => α m + β m) N := by
  refine ⟨by simp [ha.1, hb.1], ?_⟩
  rw [mk_conv, Dop_mul]
  have hαβ : mk (fun m => α m + β m) = mk α + mk β := by ext n; simp
  rw [hαβ, Dop_add]
  have e : (Dop (mk α) + Dop (mk β)) * (mk a * mk b) = (Dop (mk α) * mk a) * mk b + mk a * (Dop (mk β) * mk b) := by
    ring
  rw [e]
  exact equpto_add (equpto_mul ha.2 (equpto_refl N _)) (equpto_mul (equpto_refl N _) hb.2)

/-- **Signs**: `(-1)^size`. -/
theorem rec_sign {a α : ℕ → ℚ} {N : ℕ} (ha : Rec a α N) :
    Rec (fun n => (-1) ^ n * a n) (fun m => (-1) ^ m * α m) N := by
  refine ⟨by simp [ha.1], ?_⟩
  have hr : ∀ c : ℕ → ℚ, mk (fun n => (-1) ^ n * c n) = rescale (-1 : ℚ) (mk c) := by
    intro c; ext n; rw [coeff_mk, coeff_rescale, coeff_mk]
  have hD : ∀ F, Dop (rescale (-1 : ℚ) F) = rescale (-1 : ℚ) (Dop F) := by
    intro F; ext n; rw [coeff_Dop, coeff_rescale, coeff_rescale, coeff_Dop]; ring
  rw [hr, hr, hD, hD, ← map_mul]
  intro n hn
  rw [coeff_rescale, coeff_rescale, ha.2 n hn]

end Slit236
