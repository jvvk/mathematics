import Influence
namespace OrderedCuts
noncomputable section
set_option maxHeartbeats 950000
structure Params (m h : ℕ) (l a c₀ : ℝ) : Prop where
  size : 3*h ≤ m+1
  cp : 0 < c₀
  lp : 0 < l
  an : 0 ≤ a
  al : a ≤ 2*l
  fine : h*c₀ ≤ (m:ℝ)/2-5*(h-1:ℝ)/6
  coarse : h*l ≤ (m:ℝ)/2-5*h/6
  coeff : h*a+(h-1:ℝ)*(a/l)*(2/9) ≤ h+1
  sides : ∀ b d x y : ℕ, 1 ≤ b → 1 ≤ d → b+d ≤ h+1 →
    1 ≤ x → x ≤ h+1 → 1 ≤ y → y ≤ h+1 →
    (costSide l a b d x + costSide l a d b y)*(1+z h*(1+1/(2*c₀))) < 1

theorem params {m h : ℕ} (h₀ : 3 ≤ h) (h₁ : 104*(h-1) < 29*(m-1)) :
    ∃ l a c₀, Params m h l a c₀ := by
  have h₂ : 3*h ≤ m+1 := by omega
  have h₃ : (3:ℝ) ≤ h := by exact_mod_cast h₀
  have hp : (0:ℝ) < h := by positivity
  have hm : 104*((h:ℝ)-1) < 29*((m:ℝ)-1) := by
    have : 104*h + 29 < 29*m + 104 := by omega
    have : 104*(h:ℝ) + 29 < 29*m + 104 := by exact_mod_cast this
    linarith
  by_cases hh : h ≤ 24
  · have b : (2:ℝ)/3 ≤ L h := by
      unfold L
      rw [le_div_iff₀ (by positivity)]
      have : 4*h ≤ A h := by unfold A; omega
      have : 4*(h:ℝ) ≤ A h := by exact_mod_cast this
      linarith
    have lp : 0 < L h := by linarith
    have an : 0 < (h:ℝ)-1 := by linarith
    have sp : 0 < s h := by unfold s z; positivity
    have ll : h*L h ≤ (m:ℝ)/2-5*h/6 := by
      unfold L
      have : A h + 5*h ≤ 3*m := by unfold A; omega
      have : (A h:ℝ) + 5*h ≤ 3*m := by exact_mod_cast this
      field_simp
      linarith
    have ss : s h * (1 + 2*(h-1:ℝ)/(9*h*L h)) = 1+1/(h:ℝ) := by
      unfold s z
      rw [div_mul_cancel₀ _ (by positivity)]
    refine ⟨L h,s h,c h,h₂,by unfold c; positivity,lp,sp.le,?_,?_,ll,?_,?_⟩
    · have ub : s h ≤ 1+1/(h:ℝ) := by
        rw [← ss]
        exact le_mul_of_one_le_right sp.le (le_add_of_nonneg_right (by positivity))
      have : 1/(h:ℝ) ≤ 1/3 := by gcongr
      linarith
    · unfold c
      rw [mul_add,show (h:ℝ)*(5/(6*h)) = 5/6 by field_simp]
      linarith
    · apply le_of_eq
      field_simp at ss ⊢
      linarith
    · intro b d x y hb hd hbd hX hx hY hy
      exact small_test h₀ hh hb hd hbd hX hx hY hy
  · have h25 : (25:ℝ) ≤ h := by exact_mod_cast (by omega : 25 ≤ h)
    refine ⟨0.9,0.8,0.94,h₂,by norm_num,by norm_num,by norm_num,by norm_num,
      by linarith,by linarith,by norm_num; linarith,?_⟩
    intro b d x y hb hd _ hX _ hY _
    have w : z h ≤ 26/25 := by
      unfold z
      have u : 1/(h : ℝ) ≤ 1/25 := one_div_le_one_div_of_le (by norm_num) h25
      linarith
    have zv : 0 ≤ z h := by unfold z; positivity
    refine lt_of_le_of_lt (mul_le_mul (large hb hd hX hY)
      (show 1+z h*(1+1/(2*0.94)) ≤ 1+(26/25)*(1+1/(2*0.94)) by gcongr)
      (by positivity) (by norm_num)) ?_
    norm_num
end
end OrderedCuts
