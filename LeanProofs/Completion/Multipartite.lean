import LeanProofs.Completion.TailFactor

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
open Many
/-- Corollary 2. Each coordinate of the tuple of local operators is Hermitian.
Dimensions may differ, and zero input vectors are allowed. -/
theorem multipartite (m : ℕ) (ds : List ℕ)
    (H : Matrix (Index m ds) (Index m ds) ℂ) (h : H.IsHermitian)
    (a : Factors m ds)
    (hp : ∀ t, ∃ b : Factors m ds, evolve H (initial m ds a) t = initial m ds b) :
    ∃ L : LocalOps m ds, ∀ t, evolve H (initial m ds a) t = independent m ds L a t := by
  induction ds generalizing m with
  | nil =>
    change Matrix (Fin m) (Fin m) ℂ at H
    exact ⟨⟨H,h⟩,fun _ => rfl⟩
  | cons n ds ih =>
    change Matrix (Fin m × Index n ds) (Fin m × Index n ds) ℂ at H
    change (Fin m → ℂ) × Factors n ds at a
    obtain ⟨x,y⟩ := a
    by_cases k : x = 0
    · subst x
      refine ⟨(⟨0,isHermitian_zero⟩,idle n ds),fun t => ?_⟩
      change evolve H (pairState 0 (initial n ds y)) t =
        pairState (evolve (0 : Matrix (Fin m) (Fin m) ℂ) 0 t) (independent n ds (idle n ds) y t)
      have z (f : Index n ds → ℂ) : pairState (0 : Fin m → ℂ) f = 0 := by
        funext i; simp [pairState]
      simp only [z,evolve,mulVec_zero]
    have u (t : ℝ) : ∃ c d, evolve H (pairState x (initial n ds y)) t = pairState c d := by
      obtain ⟨b,e⟩ := hp t
      change (Fin m → ℂ) × Factors n ds at b
      obtain ⟨f,g⟩ := b
      exact ⟨f,initial n ds g,e⟩
    obtain ⟨A,B,hA,hB,e⟩ := bipartite H h x (initial n ds y) u
    have v (t : ℝ) : ∃ z, evolve B (initial n ds y) t = initial n ds z := by
      apply tail_factor (evolve_nonzero A k t)
      rw [←e]
      exact hp t
    obtain ⟨L,r⟩ := ih n B hB y v
    refine ⟨(⟨A,hA⟩,L),fun t => ?_⟩
    change evolve H (pairState x (initial n ds y)) t =
      pairState (evolve A x t) (independent n ds L y t)
    rw [e,r]
end ProductTrajectory
end
