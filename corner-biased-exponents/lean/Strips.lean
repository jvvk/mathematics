import ExitBox
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def bundle (b : Bool) (x : ℤ) (t : ℕ) (D : ℝ) : ℕ → Set Pattern
  | 0 => univ
  | j+1 => narrow b x t 0 D ∩ bundle b (x+2*t) t D j
lemma bundle_data (b : Bool) (x : ℤ) (t : ℕ) (D : ℝ) (j : ℕ) :
    MeasurableSet (bundle b x t D j) ∧
    depends (bundle b x t D j) (strip b x (x+2*t*j)) := by
  induction j generalizing x with
  | zero => exact ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
  | succ j ih =>
    rw [bundle]
    refine ⟨(narrow_meas ..).inter (ih _).1,?_⟩
    intro w v e
    rw [Nat.cast_succ,mul_add,mul_one] at e
    apply and_congr
    · apply narrow_dep b x t D w v
      rintro i ⟨f,l,h⟩
      exact e ⟨f,l,by have : 0 ≤ (2:ℤ)*t*j := by positivity
                      omega⟩
    · apply (ih _).2 w v
      rintro i ⟨f,l,h⟩
      exact e ⟨f,by omega,by omega⟩
theorem bundle_prob {p q : Bias} {B : ℝ} {M T : ℕ} (v : config p q B M)
    (h : 1 ≤ T) (b : Bool) {x : ℤ} (e : x%2=0) (j : ℕ) :
    (law p q).real (bundle b x (M*T^2) (squared B T) j) ≤ (1/4096:ℝ)^j := by
  induction j generalizing x with
  | zero => simp [bundle]
  | succ j ih =>
    have d : 128 ≤ squared B T := by
      have a : (1:ℝ) ≤ T := by exact_mod_cast h
      have c : 1024 ≤ 1024*B*T := by nlinarith [v.1]
      unfold squared; nlinarith
    rw [bundle,pow_succ' _ j]
    rw [disjoint_factor p q (narrow_meas ..) (bundle_data ..).1 (narrow_dep _ _ _ _)
      (bundle_data ..).2 (Set.disjoint_left.mpr (by rintro i ⟨_,_,l⟩ ⟨_,r,_⟩; omega))]
    exact mul_le_mul ((interval_bound p q b e _ _ d).trans
      ((v.2.2.2 b T h).trans (small_cost v))) (ih (by omega)) measureReal_nonneg (by norm_num)
#print axioms bundle_prob
end Corner.Bands

