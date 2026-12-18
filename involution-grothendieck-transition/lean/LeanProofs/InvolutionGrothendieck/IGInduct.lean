import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCore

open IGF

namespace IG

/-- Reachability from base triples `B` along valid step edges. -/
inductive Reach (N : ℕ) (B : Inv → ℕ → ℕ → Prop) : Inv → ℕ → ℕ → Prop
  | base {y : Inv} {j k : ℕ} : B y j k → Reach N B y j k
  | edge {v : Inv} {j k d : ℕ} :
      Edge N v j k d → Reach N B v j k →
      Reach N B (theta N d v) (sv d j) (sv d k)

section
variable {S : Type*} [CommRing S] [IsDomain S]

/-- Hypotheses: `hB` (base triples satisfy Main) and `hE` (edge transfer). -/
theorem reach_main (β : S) (G : Inv → P S) (N : ℕ) (B : Inv → ℕ → ℕ → Prop)
    (hB : ∀ y j k, B y j k → Main β G N y j k)
    (hE : ∀ v j k d, Edge N v j k d → Main β G N v j k →
      Main β G N (theta N d v) (sv d j) (sv d k)) :
    ∀ y j k, Reach N B y j k → Main β G N y j k := by
  intro y j k h
  induction h with
  | base hb => exact hB _ _ _ hb
  | edge he _ ih => exact hE _ _ _ _ he ih

end

/-- Local condition: each admissible triple is base or has an admissible
predecessor via an `Edge` with the correct image. -/
theorem admissible_reach (N : ℕ) (B : Inv → ℕ → ℕ → Prop)
    (hloc : ∀ n y j k, Admissible n N y j k →
      B y j k ∨ ∃ v j' k' d, Admissible n N v j' k' ∧ Edge N v j' k' d ∧
        theta N d v = y ∧ sv d j' = j ∧ sv d k' = k) :
    ∀ n y j k, Admissible n N y j k → Reach N B y j k := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ allInvs N, linv N z ≤ M :=
    ⟨(allInvs N).toFinset.sup (linv N),
      fun z hz => Finset.le_sup (f := linv N) (List.mem_toFinset.mpr hz)⟩
  have key : ∀ m, ∀ n y j k, Admissible n N y j k → M - linv N y = m →
      Reach N B y j k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n y j k hA hm
      have hy := hM y hA.2.1
      rcases hloc n y j k hA with hb | ⟨v, j', k', d, hAv, hE, hth, hj, hk⟩
      · exact Reach.base hb
      · have hle := hM v hAv.2.1
        have hstep := hE.linv_step
        rw [hth] at hstep
        have hr := ih (M - linv N v) (by omega) n v j' k' hAv rfl
        have h2 := Reach.edge hE hr
        rw [hth, hj, hk] at h2
        exact h2
  exact fun n y j k hA => key _ n y j k hA rfl

section
variable {S : Type*} [CommRing S] [IsDomain S]

/-- Conditional transition theorem. -/
theorem transition_conditional (β : S) (G : Inv → P S) (N : ℕ)
    (B : Inv → ℕ → ℕ → Prop)
    (hB : ∀ y j k, B y j k → Main β G N y j k)
    (hE : ∀ v j k d, Edge N v j k d → Main β G N v j k →
      Main β G N (theta N d v) (sv d j) (sv d k))
    (hloc : ∀ n y j k, Admissible n N y j k →
      B y j k ∨ ∃ v j' k' d, Admissible n N v j' k' ∧ Edge N v j' k' d ∧
        theta N d v = y ∧ sv d j' = j ∧ sv d k' = k) :
    TransitionGoal β G N := by
  intro n y j k hA
  exact reach_main β G N B hB hE y j k (admissible_reach N B hloc n y j k hA)

end

#print axioms reach_main
#print axioms admissible_reach
#print axioms transition_conditional

end IG
