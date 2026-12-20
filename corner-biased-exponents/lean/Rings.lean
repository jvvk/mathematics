import Resolution
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def box (a k : ℤ) (T : ℕ) : Tile :=
  ⟨a+k*T^2,a+2*k*T^2,if k=0 then 0 else 8*T^2⟩
def reachR (k : ℤ) (T : ℕ) := (if k=0 then 160 else 2*|k|+8)*(T:ℤ)^2
def disk (b : Bool) (a k : ℤ) (T : ℕ) :=
  segment b (a-reachR k T) (a+reachR k T)
def shell (b : Bool) (a k : ℤ) (T U : ℕ) := disk b a k T \ disk b a k U
lemma shell_in {T U : ℕ} (v : U ≤ T) (b : Bool) (a k : ℤ) :
    disk b a k U ⊆ disk b a k T := by
  have e : reachR k U ≤ reachR k T := by
    unfold reachR
    apply mul_le_mul_of_nonneg_left _ (by split <;> positivity)
    gcongr
  exact seg_sub (by omega) (by omega)
lemma box_shell (b : Bool) (a k : ℤ) {T U : ℕ} (l : 2*U ≤ T)
    (m : k=0 ∨ 64 ≤ |k|) :
    (box a k T).area b ⊆ shell b a k T U := by
  by_cases z : k=0
  · simp [box,z,Tile.area,segment,strip,Set.subset_def]
  have p := m.resolve_left z
  have v : 4*(U:ℤ)^2 ≤ (T:ℤ)^2 := by
    have g : 2*(U:ℤ) ≤ T := by exact_mod_cast l
    nlinarith
  have t : 2*(U:ℤ)^2 ≤ (T:ℤ)^2 := by nlinarith
  simp only [box,Tile.area,shell,disk,reachR,z,ite_false,segment,strip,Set.subset_def,
    mem_ofPred_eq,mem_sdiff]
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h] at *
    have f := mul_le_mul_of_nonneg_right p (sq_nonneg (U:ℤ))
    have g := mul_le_mul_of_nonneg_right p (sq_nonneg (T:ℤ))
    have j := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ k-8)
    have u : a+k*T^2 ≤ a+2*k*T^2 := by nlinarith
    rw [min_eq_left u,max_eq_right u]
    intro i hi
    refine ⟨⟨hi.1,by linarith [hi.2.1],by linarith [hi.2.2]⟩,fun e => ?_⟩
    linarith [hi.2.1,e.2.2]
  · rw [abs_of_nonpos h] at *
    have f := mul_le_mul_of_nonneg_right p (sq_nonneg (U:ℤ))
    have g := mul_le_mul_of_nonneg_right p (sq_nonneg (T:ℤ))
    have j := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ -k-8)
    have u : a+2*k*T^2 ≤ a+k*T^2 := by nlinarith
    rw [min_eq_right u,max_eq_left u]
    intro i hi
    refine ⟨⟨hi.1,by linarith [hi.2.1],by linarith [hi.2.2]⟩,fun e => ?_⟩
    linarith [hi.2.2,e.2.1]
#print axioms box_shell
end Corner.Bands

