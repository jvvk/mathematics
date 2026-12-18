import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCore
import LeanProofs.InvolutionGrothendieck.IGOp
import LeanProofs.InvolutionGrothendieck.IGAsc
import LeanProofs.InvolutionGrothendieck.IGTransport

open IGF

namespace IG

section Apply

variable {S : Type*} [CommRing S] [IsDomain S]

theorem apply_step (β : S) (N : ℕ) (G : Inv → P S) (hg : IsInvGroth β N G)
    (v : Inv) (j k d : ℕ) (edge : Edge N v j k d)
    (T U : Finset Inv) (hsub : T ⊆ KmFin N v j ∪ KpFin N v k)
    (p : Prop) [Decidable p]
    (cert : if p then StepTDb N d T U else StepTD N d T U) :
    (if p then Dop β d (Sy β G N v T) + MvPolynomial.C β * Sy β G N v T
      else Dop β d (Sy β G N v T)) = Sy β G N (theta N d v) U := by
  have E : ∀ u ∈ T, EdgeElem N d v u := fun u hu => edge.elems u (hsub hu)
  have hm : linv N v = linv N (theta N d v) + 1 := edge.linv_step
  have hSy : ∀ (y : Inv) (T : Finset Inv),
      Sy β G N y T = wsum (linv N) (MvPolynomial.C β) G (linv N y) T :=
    fun _ _ => rfl
  let desc : Inv → Prop := fun u => ev u (d + 1) < ev u d
  have hθ : ∀ u ∈ T, theta N d (theta N d u) = u := fun u hu => (E u hu).theta_invol
  have hflip : ∀ u ∈ T, desc (theta N d u) ↔ ¬ desc u := by
    intro u hu
    have e := E u hu
    constructor
    · intro h1 h2
      have := e.flip_desc h2
      exact lt_asymm this h1
    · intro hn
      have h : ev u d < ev u (d + 1) := by
        rcases e.strict with h | h
        · exact h
        · exact absurd h hn
      exact e.flip_asc h
  have hr : ∀ u ∈ T, desc u → linv N u = linv N (theta N d u) + 1 :=
    fun u hu h => (E u hu).shift_desc h
  have hD : ∀ x : P S, Dop β d (MvPolynomial.C β * x) = MvPolynomial.C β * Dop β d x :=
    fun x => Dop_C_mul β d x
  have hdesc : ∀ u ∈ T, desc u → Dop β d (G u) = G (theta N d u) := by
    intro u hu h
    exact Dop_eq_of_IsD (hg.desc d edge.d_pos edge.d_lt u (E u hu).mem h)
  have hasc : ∀ u ∈ T, ¬ desc u → Dop β d (G u) = -(MvPolynomial.C β) * G u := by
    intro u hu hn
    have e := E u hu
    have h : ev u d < ev u (d + 1) := by
      rcases e.strict with h | h
      · exact h
      · exact absurd h hn
    exact Dop_eq_of_IsD (hg.asc d edge.d_pos edge.d_lt u e.mem h)
  have hlow : ∀ u ∈ T, linv N (theta N d v) + 1 ≤ linv N u := by
    intro u hu
    have := (E u hu).linv_le
    omega
  rw [hSy, hSy]
  rw [hm]
  by_cases hp : p
  · rw [if_pos hp] at cert ⊢
    exact transport_TDb (linv N) (theta N d) desc (linv N (theta N d v)) T U hθ hflip hr
      (MvPolynomial.C β) G (Dop β d) hD hdesc hasc hlow cert
  · rw [if_neg hp] at cert ⊢
    have hTD : TD (theta N d) desc T U := by
      refine ⟨?_, ?_⟩
      · intro u hu hn
        apply cert.1 u hu
        rcases (E u hu).strict with h | h
        · exact h
        · exact absurd h hn
      · have h2 := cert.2
        unfold Desc at h2
        rwa [Finset.filter_filter] at h2
    exact transport_TD (linv N) (theta N d) desc (linv N (theta N d v)) T U hθ hflip hr
      (MvPolynomial.C β) G (Dop β d) hD hdesc hasc hlow hTD

end Apply

end IG

#print axioms IG.apply_step
