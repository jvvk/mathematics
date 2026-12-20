import Finite
import Mathlib
namespace OrderedCuts
noncomputable section
set_option maxHeartbeats 1200000

lemma bin_eq (a d : ℕ) : bin a d = (a+d).choose a := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega : a ≤ a+d)]
  simp [bin]

lemma bin_mono (a b d : ℕ) : bin a d ≤ bin (a+b) d := by
  rw [bin_eq, bin_eq, ← Nat.choose_symm (by omega : a ≤ a+d),
    ← Nat.choose_symm (by omega : a+b ≤ a+b+d), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  exact Nat.choose_le_choose d (by omega)

lemma binpos (a d : ℕ) : 0 < (bin a d : ℝ) := by
  rw [bin_eq]
  exact_mod_cast Nat.choose_pos (by omega : a ≤ a+d)

lemma An (h : ℕ) (l : 3 ≤ h) : 0 < A h := by unfold A; omega
lemma Bn (h : ℕ) (l : 3 ≤ h) : 0 < B h := by unfold B; have := An h l; omega

def L (h : ℕ) : ℝ := A h / (6 * (h:ℝ))
def z (h : ℕ) : ℝ := 1 + 1/(h:ℝ)
def c (h : ℕ) : ℝ := L h + 5/(6*(h:ℝ))
def s (h : ℕ) : ℝ := z h / (1 + 2*((h:ℝ)-1)/(9*h*L h))
def r (a d : ℕ) : ℝ := 1 / (↑((a+d).choose a) : ℝ)
def F (h a b d : ℕ) := (r a d - r (a+b) d)/(L h + s h * r a d)

lemma sval (h : ℕ) (l : 3 ≤ h) : s h = (S h : ℝ) / (6*h*B h) := by
  have h₁ : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h₂ : 0 < (A h:ℝ) := by exact_mod_cast An h l
  have h₃ : 0 < (B h:ℝ) := by exact_mod_cast Bn h l
  have h₄ : (B h:ℝ) = 3*A h+4*((h:ℝ)-1) := by
    unfold B; push_cast [Nat.cast_sub (show 1 ≤ h by omega)]; ring
  unfold s L z S
  push_cast
  have hx : 0 < (h:ℝ)-1 := by
    have : (3:ℝ) ≤ h := by exact_mod_cast l
    linarith
  field_simp
  rw [h₄]
  ring

lemma botpos (h a b d : ℕ) (l : 3 ≤ h) : 0 < bot h a b d := by
  have := An h l
  have := Bn h l
  have hk : 0 < bin a d := by exact_mod_cast binpos a d
  have hr : 0 < bin (a+b) d := by exact_mod_cast binpos (a+b) d
  unfold bot
  positivity

lemma F_eq (h a b d : ℕ) (l : 3 ≤ h) :
    F h a b d = (top h a b d : ℝ) / bot h a b d := by
  have h₁ : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h₂ : 0 < (A h:ℝ) := by exact_mod_cast An h l
  have h₃ : 0 < (B h:ℝ) := by exact_mod_cast Bn h l
  have hk := binpos a d
  have hr := binpos (a+b) d
  unfold F r L top bot
  rw [sval h l, ← bin_eq, ← bin_eq]
  push_cast [Nat.cast_sub (bin_mono a b d)]
  field_simp

lemma F_le (h a b d : ℕ) (l : 3 ≤ h) (hd : 1 ≤ d) (du : d ≤ h+1) :
    F h a b d ≤ (peak h a b:ℝ) / 100000 := by
  rw [F_eq h a b d l]
  have hb := botpos h a b d l
  have k : top h a b d * 100000 < peak h a b * bot h a b d :=
    (Nat.div_lt_iff_lt_mul hb).mp (side_le (a:=a) (b:=b) hd du)
  apply le_of_lt
  apply (div_lt_div_iff₀ (by exact_mod_cast hb) (by norm_num)).mpr
  exact_mod_cast k

lemma factor_eq (h : ℕ) (l : 3 ≤ h) :
    1 + z h * (1 + 1 / (2 * c h)) = (factor h : ℝ) / (h * ((A h : ℝ) + 5)) := by
  have h₁ : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have h₂ : 0 < (A h:ℝ) := by exact_mod_cast An h l
  unfold c L z factor
  push_cast
  field_simp
  ring

theorem small_test {h a b d e : ℕ} (l : 3 ≤ h) (u : h ≤ 24) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hs : a+b ≤ h+1) (hd : 1 ≤ d) (du : d ≤ h+1)
    (he : 1 ≤ e) (eu : e ≤ h+1) :
    (F h a b d + F h b a e) * (1 + z h * (1 + 1 / (2 * c h))) < 1 := by
  rw [factor_eq h l]
  have h₁ : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (add_le_add (F_le h a b d l hd du) (F_le h b a e l he eu)) (by positivity)) ?_
  rw [← add_div, div_mul_div_comm, div_lt_iff₀ (by positivity), one_mul, ← mul_assoc]
  exact_mod_cast peak_test l u ha hb hs

#print axioms small_test
end
end OrderedCuts
