import LeanProofs.Completion.PairState

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Theorem 1, including zero inputs. No hypotheses on the spectrum. -/
theorem bipartite (H : Matrix (m × n) (m × n) ℂ) (h : H.IsHermitian)
    (a : m → ℂ) (b : n → ℂ)
    (hp : ∀ t, ∃ x y, evolve H (pairState a b) t = pairState x y) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian ∧ B.IsHermitian ∧
      ∀ t, evolve H (pairState a b) t = pairState (evolve A a t) (evolve B b t) := by
  obtain ⟨S,W,_,o,e⟩ := reshape_spectrum h (pairState a b)
  have p (t : ℝ) : ∃ x y, (∑ s : S, ch (s:ℝ) t • W s) = vecMulVec x y := by
    obtain ⟨x,y,u⟩ := hp t
    refine ⟨x,y,?_⟩
    rw [Finset.sum_coe_sort S (fun s => ch s t • W s),←e,u]
    rfl
  obtain ⟨k,U,V,X,Y,f,g,_,_,u,v,z⟩ := ProductTrajectory.main (fun s : S => s.val)
    (fun s => W s) (fun s r d => o s r (fun l => d (Subtype.ext l))) p
  obtain ⟨A,hA,E⟩ := generators U f X u
  obtain ⟨B,hB,F⟩ := generators V g Y v
  have r (t : ℝ) : evolve H (pairState a b) t =
      pairState (evolve A (∑ i ∈ U, X i) t) (evolve B (∑ i ∈ V, Y i) t) := by
    apply reshape_inj
    rw [e,E,F,←Finset.sum_coe_sort S (fun s => ch s t • W s)]
    exact z t
  have s := r 0
  simp only [evolve_zero] at s
  refine ⟨A,B,hA,hB,fun t => ?_⟩
  rw [r]
  unfold evolve
  rw [←pair_action,←pair_action,s]
end ProductTrajectory
end
