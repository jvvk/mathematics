import Modes
noncomputable section
namespace Corner
open Filter

lemma combine {x : ℕ → Four} (f : ℕ → ℝ)
    (ha : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, |project x (quad alpha) n| ≤ A/f n)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, |project x (quad (5-alpha)) n| ≤ B/f n)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |project x oneMode n| ≤ C/f n)
    (hd : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, |project x fourMode n| ≤ D/f n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |(x n).K| ≤ K/f n := by
  obtain ⟨A,pa,a⟩ := ha
  obtain ⟨B,pb,b⟩ := hb
  obtain ⟨C,pc,c⟩ := hc
  obtain ⟨D,pd,d⟩ := hd
  refine ⟨4*Real.sqrt 17/17*(B+A)+4/3*(C+D),by positivity,?_⟩
  filter_upwards [a,b,c,d] with n an bn cn dn
  rw [reconstruct]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*Real.sqrt 17/17),
    abs_of_pos (by norm_num : (0:ℝ) < 4/3),add_div,mul_div_assoc _ (B+A),mul_div_assoc _ (C+D),add_div,add_div]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add bn an)) (by positivity))
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add cn dn)) (by positivity))

lemma coarse {x : ℕ → Four} (h : Syst x (fun _ => 1)) :
    decay (fun n => (x n).K) alpha := by
  have := alpha_bounds
  exact combine (x:=x) (fun n => (n:ℝ)^alpha)
    (slow_bound (syst_proj h eigenSlow) le_rfl (by linarith))
    (slow_bound (syst_proj h eigenLast) (by linarith) (by linarith))
    (slow_bound (syst_proj h eigenOne) (by linarith) (by norm_num))
    (slow_bound (syst_proj h eigenFour) (by linarith) (by norm_num))

theorem dichotomy {x : ℕ → Four} (h : Syst x (fun _ => 1))
    (h' : Syst x (fun n => 1/(n:ℝ)^alpha))
    (hx : ∀ᶠ n : ℕ in atTop, smallVec (x n) (x n).K) :
    linearDecay (fun n => (x n).K) ∨ slowLower (fun n => (x n).K) := by
  have := alpha_bounds
  rcases slow_alternative (syst_proj h eigenSlow) with z|z
  · exact Or.inl (combine (x:=x) (fun n => n) z
      (fast_bound (syst_fast h' eigenLast) (by linarith) (by linarith))
      (fast_bound (syst_fast h' eigenOne) le_rfl (by norm_num))
      (fast_bound (syst_fast h' eigenFour) (by norm_num) (by norm_num)))
  obtain ⟨c,hc,z⟩ := z
  refine Or.inr ⟨c/weight (quad alpha),div_pos hc (weight_pos _),?_⟩
  filter_upwards [hx,z] with n hn zn
  have aux : c/(n:ℝ)^alpha ≤ weight (quad alpha)*(x n).K :=
    zn.trans (dot_bound _ hn)
  rw [div_right_comm,div_le_iff₀ (weight_pos _),mul_comm]
  exact aux.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (weight_pos _).le)
#print axioms dichotomy
end Corner

