import LeanProofs.Completion.Motion

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]
/-- Intersection of all invariant subspaces containing the initial vector. -/
def cyclicSpace (H : Matrix n n ℂ) (v : n → ℂ) : Submodule ℂ (n → ℂ) :=
  sInf {K : Submodule ℂ (n → ℂ) | v ∈ K ∧ ∀ w ∈ K, H *ᵥ w ∈ K}

lemma from_orbit {H G : Matrix n n ℂ} (h : H.IsHermitian) (v : n → ℂ)
    (e : ∀ t, H *ᵥ evolve H v t = G *ᵥ evolve H v t) :
    ∀ w ∈ cyclicSpace H v, H *ᵥ w = G *ᵥ w := by
  obtain ⟨S,W,_,p,_,r⟩ := resolve h v
  let K := Submodule.span ℂ (W '' (S : Set ℝ))
  have mem {s} (u : s ∈ S) : W s ∈ K := Submodule.subset_span ⟨s,u,rfl⟩
  have vK : v ∈ K := by
    have a := r 0
    rw [evolve_zero] at a
    rw [a]
    exact K.sum_mem fun s u => K.smul_mem _ (mem u)
  have sub : cyclicSpace H v ≤ K := by
    refine sInf_le (show K ∈ _ from ⟨vK,?_⟩)
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w u =>
      obtain ⟨s,y,rfl⟩ := u
      rw [p s y]; exact K.smul_mem _ (mem y)
    | zero => rw [mulVec_zero]; exact K.zero_mem
    | add _ _ _ _ f g => rw [mulVec_add]; exact K.add_mem f g
    | smul l _ _ f => rw [mulVec_smul]; exact K.smul_mem l f
  have each (s : ℝ) (u : s ∈ S) : H *ᵥ W s = G *ᵥ W s := by
    funext i
    apply sub_eq_zero.mp
    apply ch_indep S (fun l => (H *ᵥ W l) i - (G *ᵥ W l) i) _ s u
    intro t
    have d := congrFun (e t) i
    simp only [r,mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at d
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by simpa only [mul_comm] using d)
  intro w hw
  have b : w ∈ K := sub hw
  clear hw
  induction b using Submodule.span_induction with
  | mem w u => obtain ⟨s,y,rfl⟩ := u; exact each s y
  | zero => simp
  | add _ _ _ _ f g => rw [mulVec_add,mulVec_add,f,g]
  | smul l _ _ f => rw [mulVec_smul,mulVec_smul,f]

/-- Corollary 3, with the same two generators witnessing both conclusions. -/
theorem cyclic_local {m : Type} [Fintype m] [DecidableEq m]
    (H : Matrix (m × n) (m × n) ℂ) (h : H.IsHermitian) (a : m → ℂ) (b : n → ℂ)
    (hp : ∀ t, ∃ x y, evolve H (pairState a b) t = pairState x y) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian ∧ B.IsHermitian ∧
      (∀ t, evolve H (pairState a b) t = pairState (evolve A a t) (evolve B b t)) ∧
      ∀ w ∈ cyclicSpace H (pairState a b), H *ᵥ w = localSum A B *ᵥ w := by
  obtain ⟨A,B,u,v,e⟩ := bipartite H h a b hp
  exact ⟨A,B,u,v,e,from_orbit h _ (on_orbit h u v e)⟩
end ProductTrajectory
end
