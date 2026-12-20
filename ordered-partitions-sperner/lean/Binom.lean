import Small
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1000000
variable {a b d : ℕ}
lemma rsym (a b : ℕ) : r a b = r b a := by
  unfold r
  rw [Nat.choose_symm_add,add_comm a b]
lemma rone (a : ℕ) : r a 1 = 1/((a:ℝ)+1) := by
  rw [rsym]
  simp [r,add_comm]
lemma rp (a b : ℕ) : 0 < r a b := by
  unfold r; rw [← bin_eq]
  exact one_div_pos.mpr (binpos ..)
lemma rmono (h : a ≤ b) (d : ℕ) : r b d ≤ r a d := by
  rw [rsym,rsym a]
  unfold r
  have t : 0 < (↑((d+a).choose d) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ d+a)
  exact one_div_le_one_div_of_le t (by exact_mod_cast Nat.choose_le_choose d (by omega : d+a ≤ d+b))
lemma rbound (a : ℕ) (hd : 1 ≤ d) : r a d ≤ 1/((a:ℝ)+1) := by
  rw [← rone,rsym,rsym a]
  exact rmono hd _
lemma rhalf (ha : 1 ≤ a) (hd : 1 ≤ d) : r a d ≤ 1/2 := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast ha
  exact (rbound a hd).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

lemma rec_r (a d : ℕ) :
    r (a+1) d = r a d * ((a:ℝ)+1) / (a+d+1) := by
  unfold r
  rw [show a+1+d = a+d+1 by omega]
  have e : (((a+d+1).choose (a+1) : ℕ):ℝ)*(a+1) =
      ((a:ℝ)+d+1)*↑((a+d).choose a) := by exact_mod_cast (Nat.add_one_mul_choose_eq (a+d) a).symm
  have k : 0 < (↑((a+d).choose a):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : a ≤ a+d)
  have l : 0 < (↑((a+d+1).choose (a+1)):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a+1 ≤ a+d+1)
  field_simp
  linarith

lemma rdif (a d : ℕ) : r a d - r (a+1) d = r a d * d / (a+d+1:ℝ) := by
  rw [rec_r]; field_simp; ring

lemma decrease (ha : 1 ≤ a) (hd : 1 ≤ d) :
    r a (d+1)-r (a+1) (d+1) ≤ r a d-r (a+1) d := by
  rw [rdif,rdif,rsym a (d+1), rec_r,rsym d a,Nat.cast_succ]
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have p := rp a d
  rw [add_comm (d:ℝ) (a:ℝ)]
  field_simp
  nlinarith

def dropR (a b d : ℕ) := r a d - r (a+b) d
lemma drop_nn (a b d : ℕ) : 0 ≤ dropR a b d := sub_nonneg.mpr (rmono (by omega) _)
lemma drop_max (ha : 1 ≤ a) (b : ℕ) (hd : 1 ≤ d) :
    dropR a b d ≤ 1/((a:ℝ)+1) - 1/(a+b+1:ℝ) := by
  induction b with
  | zero => simp [dropR]
  | succ b ih =>
    have h : r (a+b) d-r (a+b+1) d ≤ r (a+b) 1-r (a+b+1) 1 := by
      clear ih
      induction d, hd using Nat.le_induction with
      | base => exact le_rfl
      | succ d hd ihd => exact (decrease (by omega : 1 ≤ a+b) hd).trans ihd
    rw [rone,rone] at h
    unfold dropR at *
    push_cast at *
    rw [← add_assoc, ← add_assoc (a:ℝ)]
    linarith

lemma rtimes (ha : 2 ≤ a) (hd : 1 ≤ d) :
    r a d ≤ 1/((d:ℝ)*(a+1)) := by
  have h1 : (2:ℝ) ≤ a := by exact_mod_cast ha
  induction d, hd using Nat.le_induction with
  | base => simp [rone]
  | succ d hd ih =>
    have h2 : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [rsym,rec_r,rsym d a,Nat.cast_succ]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (by positivity)) (by positivity))
    field_simp
    nlinarith

lemma rel_drop (a b d : ℕ) :
    r a b - r (a+d) b ≤ r a b * (d:ℝ)*b/(a+b+1:ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have l := rdif (a+d) b
    have m : r (a+d) b * b / (↑(a+d:ℕ) + b + 1 : ℝ) ≤ r a b * b / (a+b+1:ℝ) := by
      have := rp a b
      push_cast
      gcongr
      · exact rmono (by omega) b
      · linarith
    rw [← l] at m
    rw [← add_assoc, Nat.cast_succ]
    linear_combination ih + m

lemma reverse_bound (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    r (a+b) d * (r a b-r (a+d) b) ≤ r a b*b/(a+b+1:ℝ)^2 := by
  have x := rp a b
  have ip : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine le_trans (mul_le_mul (rtimes (by omega : 2 ≤ a+b) hd) (rel_drop a b d)
    (sub_nonneg.mpr (rmono (by omega) b)) (by positivity)) ?_
  rw [Nat.cast_add]
  field_simp
  exact le_rfl
#print axioms reverse_bound
end OrderedCuts
