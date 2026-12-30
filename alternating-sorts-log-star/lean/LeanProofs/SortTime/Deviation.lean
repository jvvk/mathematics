import LeanProofs.SortTime.Compare
import LeanProofs.SortTime.Tails

/-! The two buffered iterated logarithms, using natural-number arguments. -/
namespace SortTime
noncomputable section

theorem logStar_mono : Monotone logStar := by
  intro x y h
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    by_cases hx : x ≤ 1
    · rw [logStar, dite_eq_left hx]; omega
    have hy : ¬ y ≤ 1 := by omega
    have e (a : ℕ) (ha : ¬ a ≤ 1) : logStar a = 1 + logStar (Nat.log 2 a) := by
      rw [logStar, dite_eq_right ha]
    rw [e x hx, e y hy]
    exact Nat.add_le_add_left (ih _ (Nat.log_lt_self 2 (by omega)) (Nat.log_mono_right h)) _

theorem logStar_le (x : ℕ) : logStar x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [logStar]
    split
    · omega
    · have hl := Nat.log_lt_self 2 (x := x) (by omega)
      have := ih _ hl
      omega

def D {m n : ℕ} (A : Mat m n) :=
  (U A - 2 * logStar n.sqrt) + (2 * logStar (n ^ 8) - V A)

def dMean (m n : ℕ) : ℝ := avg (fun A : Mat m n => (D A : ℝ))

variable {m n b a : ℕ}

theorem log_buffers (hlarge : 65536 ≤ Nat.log 2 n)
    (hm : Nat.log 2 n ≤ m) (hm' : m ≤ 4096 * (Nat.log 2 n + 1))
    (ha : a ≤ m) (ha' : m ≤ a ^ 4) :
    1 + logStar a.sqrt ≤ logStar n.sqrt ∧ logStar (n ^ 8) ≤ 1 + logStar (a ^ 8) := by
  let L := Nat.log 2 n
  have hn : 1 < n := by
    by_contra! h
    have hh : Nat.log 2 n ≤ 0 := (Nat.log_mono_right (b := 2) h).trans (by simp)
    omega
  have hp : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL : 65536 ≤ L := hlarge
  have hs : 2 * a.sqrt ≤ L := by
    have hsq := Nat.sqrt_le a
    have hl : 16384 * (L + 1) ≤ L * L := by nlinarith
    change m ≤ 4096 * (L + 1) at hm'
    nlinarith
  have hns : 1 < n.sqrt := by
    apply Nat.le_sqrt.mpr
    exact le_trans (show 2 * 2 ≤ 2 ^ L from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ L by omega)) hp
  constructor
  · have he : a.sqrt ≤ Nat.log 2 n.sqrt := by
      apply Nat.le_log_of_pow_le (by decide)
      apply Nat.le_sqrt.mpr
      rw [← pow_add,← two_mul]
      exact (Nat.pow_le_pow_right (by omega) hs).trans hp
    conv_rhs => rw [logStar, dite_eq_right hns.not_ge]
    exact Nat.add_le_add_left (logStar_mono he) _
  · have he : Nat.log 2 (n ^ 8) ≤ a ^ 8 := by
      have hn' : n ^ 8 < (2 ^ (L + 1)) ^ 8 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by decide)
      rw [← pow_mul] at hn'
      have hlog := Nat.log_lt_of_lt_pow (by positivity) hn'
      have hla : L ≤ a ^ 4 := hm.trans ha'
      rw [show a ^ 8 = (a ^ 4) ^ 2 by ring]
      nlinarith [Nat.pow_le_pow_left hla 2]
    have hn8 : 1 < n ^ 8 := one_lt_pow₀ hn (by decide)
    conv_lhs => rw [logStar, dite_eq_right hn8.not_ge]
    exact Nat.add_le_add_left (logStar_mono he) _

theorem D_le {M : Mat m n} {F : Mat b a}
    (hu : U M ≤ U F + 2) (hv : V F + 2 ≤ V M)
    (hl : 1 + logStar a.sqrt ≤ logStar n.sqrt ∧ logStar (n ^ 8) ≤ 1 + logStar (a ^ 8)) :
    D M ≤ D F := by
  unfold D; omega

theorem D_good {M : Mat m n} {f u : Fin b → Fin n} {g : Fin a → Fin m}
    {k r q p : ℕ} (h : Frame (tr (rowSort M)) f u g k r)
    (hw : Wide (tr (rowSort M)) f r) (hd : Detect M q p)
    (hq : q ≤ r) (hp : r + width a ≤ p)
    (hlarge : 65536 ≤ Nat.log 2 n)
    (hm : Nat.log 2 n ≤ m) (hm' : m ≤ 4096 * (Nat.log 2 n + 1))
    (ha : a ≤ m) (ha' : m ≤ a ^ 4) :
    D M ≤ D (slice (tr (rowSort M)) f g) :=
  D_le (rectangle_U h hw) (rectangle_V h hd hq hp) (log_buffers hlarge hm hm' ha ha')

theorem deviation (A : Mat m n) : |(T A : ℝ) - 2 * logStar n| ≤ 1 + D A := by
  have ht := V_le_T_le_U A
  have hlo := logStar_mono (Nat.sqrt_le_self n)
  have hhi := logStar_mono (Nat.le_self_pow (by decide : 8 ≠ 0) n)
  have h1 : T A ≤ 1 + D A + 2 * logStar n := by unfold D; omega
  have h2 : 2 * logStar n ≤ 1 + D A + T A := by unfold D; omega
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast ‹_›

theorem square_deviation (S : Mat n n) (M : Mat b a)
    (hl : Nat.log 2 n ≤ a) (hh : a ≤ n)
    (ht : T M ≤ T S ∧ T S ≤ T M + 1) :
    |(T S : ℝ) - 2 * logStar n| ≤ 3 + |(T M : ℝ) - 2 * logStar a| := by
  have hlo : logStar n ≤ 1 + logStar a := by
    conv_lhs => rw [logStar]
    split
    · omega
    · exact Nat.add_le_add_left (logStar_mono hl) _
  have hhi := logStar_mono hh
  obtain ⟨ht1, ht2⟩ := ht
  have h1 : (T M : ℝ) ≤ T S := by exact_mod_cast ht1
  have h2 : (T S : ℝ) ≤ T M + 1 := by exact_mod_cast ht2
  have h3 : (logStar n : ℝ) ≤ 1 + logStar a := by exact_mod_cast hlo
  have h4 : (logStar a : ℝ) ≤ logStar n := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((T M : ℝ) - 2 * logStar a),
    neg_le_abs ((T M : ℝ) - 2 * logStar a)]

end
end SortTime
