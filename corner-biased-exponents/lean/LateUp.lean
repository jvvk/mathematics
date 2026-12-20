import WindowSize
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {H d a : ℤ} {b : Bool}
lemma early_eq (hd : d=1 ∨ d= -1) (x : 0<H) (b : Bool) (a : ℤ) (t : ℕ) :
    early b d H a t = crest b d H a t := by
  ext w
  constructor
  · intro e
    obtain ⟨n,y⟩ := mem_iUnion.mp e
    exact (before_iff x y t).mpr (by omega)
  intro e
  induction t with
  | zero =>
    obtain ⟨j,l,r,u,_⟩ := (crest_at x 0).mp e
    have v := walk_step hd w b j
    rw [show j-1=a by omega] at v
    rw [show j=a+↑(1:ℕ) by omega] at u v
    exact mem_iUnion.mpr ⟨⟨1,by decide⟩,by change walk w d b (a+↑(1:ℕ)) = _; omega,
      fun i l r => by change i < a+↑(1:ℕ) at r; omega⟩
  | succ t ih =>
    by_cases g : w ∈ crest b d H a t
    · obtain ⟨n,y⟩ := mem_iUnion.mp (ih g)
      exact mem_iUnion.mpr ⟨⟨n.val,by omega⟩,y⟩
    exact mem_iUnion.mpr ⟨⟨t+2,by omega⟩,show w ∈ first b d H a (t+2) by
      rw [first_diff hd x]; exact ⟨e,g⟩⟩
lemma late_up (v : WideEnough p q M) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (slow b d h a k) ≤ (1/2:ℝ)^j * (law p q).real (excursionEvent b d h a) := by
  have x : (0:ℤ)<h := by omega
  have hp := effective_ok p q b d a
  have z := v.estimate b d a u r x (by omega)
  let P := effective p q b d a
  have t : flux P / resistance P h - P * success P h k 1 ≤ (1/2:ℝ)^j * (flux P / resistance P h) := by
    rw [←first_flux]
    have hr : 0 < resistance P h := resistance_pos hp x
    apply le_of_mul_le_mul_right _ hr
    change miss P h k 1 ≤ (1/2:ℝ)^j * resistance P 1 at z
    unfold miss at z
    have nz := (resistance_pos hp x).ne'
    have pn : 0<P := hp.1
    field_simp
    linarith only [mul_le_mul_of_nonneg_left z pn.le,z]
  have l : 0 ≤ ruin P (h+1) h := by
    rw [ruin,sub_nonneg,div_le_iff₀ (resistance_pos hp (by omega : (0:ℤ)<h+1)),one_mul]
    exact (resistance_inc hp (by omega : (h:ℤ)<h+1)).le
  rw [slow_formula p q b a k hd x,early_eq hd x,real_crest p q hd x,excursion_probability p q hd x,
    excursion_fact hp x,←sub_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right t l
end Corner.Duration
