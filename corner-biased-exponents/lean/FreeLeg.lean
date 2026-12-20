import ResampleLeg
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {b l : Bool} {x y d H : ℤ} {w : Pattern}
def leg (b l : Bool) (d H x y : ℤ) :=
  if l then first (!b) (-d) H y (x-y).toNat else first (!b) d H x (y-x).toNat
lemma leg_meas (b l : Bool) (d H x y : ℤ) : MeasurableSet (leg b l d H x y) := by
  unfold leg; split <;> exact first_meas ..
lemma leg_dep (b l : Bool) (d H x y : ℤ) (a : l=false → x ≤ y) :
    depends (leg b l d H x y) (fixedLines b l y)ᶜ := by
  intro w v e
  cases l
  · apply first_dep (!b) d H x (y-x).toNat w v
    rintro i ⟨f,r⟩
    have := a rfl
    apply e; simp [fixedLines,chosen,f]; omega
  · have g (j : ℤ) (k : y ≤ j) := walk_on (w:=w) (v:=v) (b:=!b) k (-d)
      (fun i h _ => e (show (!b,i) ∈ (fixedLines b true y)ᶜ by simp [fixedLines,chosen,h]))
    have u := g (y+↑(x-y).toNat) (by omega)
    simp only [leg,ite_true,first,mem_ofPred_eq]
    refine and_congr (by omega) (forall_congr' fun j =>
      imp_congr_right fun h => imp_congr_right fun r => ?_)
    have := g j h.le; omega
lemma first_long (hd : d=1 ∨ d= -1) (h : 10 ≤ H) {n : ℕ}
    (v : w ∈ first b d H x n) : 2 ≤ n := by
  have := first_pos (by omega : 0 < H) v
  by_contra! e
  have k := v.1
  rw [show x+n=x+1 by omega] at k
  have f := walk_step hd w b (x+1)
  rw [add_sub_cancel_right] at f
  omega
lemma first_compare (p q : Bias) (hd : d=1 ∨ d= -1) (h : 10 ≤ H)
    {n m : ℕ} {K : ℝ} {z : ℤ} (v : w ∈ first b d H x n)
    (a : n ≤ m) (r : (m:ℝ)-n ≤ K*(H:ℝ)^2) (e : n%2=m%2) (i : x%2=z%2) :
    Real.exp (-(256*K)) * (law p q).real (first b d H x n) ≤
      (law p q).real (first b d H z m) := by
  have hn := first_long hd h v
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  have u : effective p q b d z = effective p q b d x := by unfold effective; rw [i]
  rw [first_mass p q hd (by omega),first_mass p q hd (by omega),u,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (atom_window (effective_ok ..) h (by omega)
    (by push_cast at r ⊢; linarith) (by omega)) (effective_ok ..).1.le
#print axioms first_compare
end Corner.Duration

