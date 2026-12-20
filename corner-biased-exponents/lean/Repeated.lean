import Multiscale
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands.Grid
def repeatTest (g : Grid) (M t J : ℕ) := {w : Pattern | ∀ i ≤ J, w ∈ g.test M (sizeAt t i)}
theorem joint_cost (g : Grid) {p q : Bias} {B : ℝ} {M t : ℕ} (v : config p q B M)
    (h : 1 ≤ t) (J : ℕ) :
    ∃ F, Cost p q (g.zone M (sizeAt t J)) F (factor B ^ (J+1)) ∧
      ∀ w ∈ g.repeatTest M t J, g.debt (sizeAt t J) w ≤ F w := by
  have le (T U : ℕ) : g.annulus M T U ⊆ g.zone M T :=
    union_subset_union sdiff_subset sdiff_subset
  induction J with
  | zero =>
    obtain ⟨F,c,u⟩ := g.credit v (T:=sizeAt t 0) (by simpa [sizeAt] using h) (U:=0) (.inl rfl)
    refine ⟨F,c.extend (le ..) (by simp),fun w e => ?_⟩
    simpa only [debt,carry_zero,mul_one] using u w (e 0 le_rfl)
  | succ J ih =>
    obtain ⟨F,c,u⟩ := ih
    have y := size_next t J
    have z : 1 ≤ sizeAt t (J+1) := Nat.one_le_iff_ne_zero.mpr (by unfold sizeAt; positivity)
    obtain ⟨G,d,k⟩ := g.credit v z (.inr y)
    have a : sizeAt t J ≤ sizeAt t (J+1) := by omega
    have l : g.zone M (sizeAt t J) ⊆ g.zone M (sizeAt t (J+1)) :=
      union_subset_union (shell_in a ..) (shell_in a ..)
    refine ⟨_,(d.mul c (g.step_disjoint ..)).extend (union_subset (le ..) l) (by rw [pow_succ' _ (J+1)]),?_⟩
    intro w e
    exact (k w (e _ le_rfl)).trans (mul_le_mul_right (u w (fun i hi => e i (by omega))) _)
theorem joint_bound (g : Grid) {p q : Bias} {B : ℝ} {M t : ℕ} (v : config p q B M)
    (h : 1 ≤ t) (J : ℕ) :
    (law p q).real (g.repeatTest M t J) ≤ (1/4096:ℝ)^(J+1) := by
  obtain ⟨F,c,u⟩ := g.joint_cost v h J
  exact (c.bound_event (E:=g.repeatTest M t J)
    fun w k => (carry_ge ..).trans (u w k)).trans
    (pow_le_pow_left₀ (factor_pos _).le v.2.2.1 _)
#print axioms joint_bound
end Corner.Bands.Grid

