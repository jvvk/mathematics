import Alternatives
noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1400000
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def Four.dot (u x : Four) := u.a*x.a+u.b*x.b+u.c*x.c+u.d*x.d
def Four.K (x : Four) := x.a+5*x.b-5*x.c+x.d
def Four.ax (x : Four) : Four :=
  ⟨-4/15*x.K,4/15*x.K-2*x.b,4/15*x.K-3*x.c,4/15*x.K-5*x.d⟩
def quad (r : ℝ) : Four := ⟨(r-5)/2,5*(3-r)/4,5*(r-2)/4,r/2⟩
def oneMode : Four := ⟨-1,5,-5/2,1/4⟩
def fourMode : Four := ⟨-1/4,-5/2,5,1⟩
def Eigen (u : Four) (r : ℝ) := ∀ x : Four, u.dot x.ax = -r*u.dot x
lemma eigenQuad {r : ℝ} (h : r^2-5*r+2 = 0) : Eigen (quad r) r := by
  intro x
  unfold Four.ax quad Four.dot Four.K
  dsimp
  linear_combination (x.a/2-5*x.b/4+5*x.c/4+x.d/2)*h
lemma eigenOne : Eigen oneMode 1 := by
  intro x; unfold oneMode Four.dot Four.ax Four.K; dsimp; ring
lemma eigenFour : Eigen fourMode 4 := by
  intro x; unfold fourMode Four.dot Four.ax Four.K; dsimp; ring
lemma eigenSlow : Eigen (quad alpha) alpha := eigenQuad alpha_root
lemma eigenLast : Eigen (quad (5-alpha)) (5-alpha) := eigenQuad (by linarith [alpha_root])
lemma reconstruct (x : Four) :
    x.K = 4*Real.sqrt 17/17*((quad (5-alpha)).dot x-(quad alpha).dot x)+
      4/3*(oneMode.dot x-fourMode.dot x) := by
  unfold quad oneMode fourMode Four.dot Four.K alpha
  dsimp
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  linear_combination (-2*x.a/17+5*x.b/17-5*x.c/17-2*x.d/17)*h
def project (x : ℕ → Four) (u : Four) (n : ℕ) := u.dot (x n)
def smallVec (x : Four) (M : ℝ) :=
  |x.a| ≤ M ∧ |x.b| ≤ M ∧ |x.c| ≤ M ∧ |x.d| ≤ M
def weight (u : Four) := |u.a|+|u.b|+|u.c|+|u.d|+1
lemma weight_pos (u : Four) : 0 < weight u := by unfold weight; positivity
lemma dot_bound (u : Four) {x : Four} {M : ℝ} (h : smallVec x M) :
    |u.dot x| ≤ weight u*M := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hM := (abs_nonneg _).trans ha
  unfold Four.dot weight
  calc
    _ ≤ |u.a*x.a|+|u.b*x.b|+|u.c*x.c|+|u.d*x.d| := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      simp only [abs_mul,add_mul,one_mul]
      exact le_trans (by gcongr) (le_add_of_nonneg_right hM)
def residual (x : ℕ → Four) (n : ℕ) : Four :=
  let v := x n
  let w := x (n+1)
  let t := v.ax
  ⟨w.a-v.a-t.a/n,w.b-v.b-t.b/n,w.c-v.c-t.c/n,w.d-v.d-t.d/n⟩
lemma residual_proj {u : Four} {r : ℝ} (he : Eigen u r) (x : ℕ → Four) (n : ℕ) :
    modeError (project x u) r n = u.dot (residual x n) := by
  unfold modeError project
  rw [show (1-r/n)*u.dot (x n) = u.dot (x n) + u.dot (x n).ax/n by rw [he]; ring]
  unfold residual Four.dot
  dsimp; ring
def Syst (x : ℕ → Four) (g : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, smallVec (residual x n) (C*g n/(n:ℝ)^2)
lemma syst_proj {x : ℕ → Four} {u : Four} {r : ℝ}
    (h : Syst x (fun _ => 1)) (he : Eigen u r) : Approx (project x u) r := by
  obtain ⟨C,hc,B⟩ := h
  refine ⟨weight u*C,mul_pos (weight_pos _) hc,?_⟩
  filter_upwards [B] with n hn
  rw [residual_proj he]
  exact (dot_bound u hn).trans (by simp [mul_div_assoc])
lemma syst_fast {x : ℕ → Four} {u : Four} {r : ℝ}
    (h : Syst x (fun n => 1/(n:ℝ)^alpha)) (he : Eigen u r) : FasterError (project x u) r := by
  obtain ⟨C,hc,B⟩ := h
  refine ⟨weight u*C,mul_pos (weight_pos _) hc,?_⟩
  filter_upwards [B] with n hn
  rw [residual_proj he]
  exact (dot_bound u hn).trans (by apply le_of_eq; ring)
end Corner

