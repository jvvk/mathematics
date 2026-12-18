import Mathlib
import LeanProofs.InvolutionGrothendieck.IGProduct
import LeanProofs.InvolutionGrothendieck.IGCore

open IGF MvPolynomial

namespace IG

theorem weight_step {S : Type*} [CommRing S] [IsDomain S]
    (β : S) (d j k : ℕ) (hjk : j ≤ k) (hex : ¬ (j = d ∧ k = d + 1))
    (D : P S →+ P S) (hD : ∀ f, IsD β d f (D f))
    (Pm Pp Qm Qp : P S)
    (hP : (1 + C β * xsP β j k) * Pm = Pp)
    (h1 : (if j = d ∨ k = d then D Pm + C β * Pm else D Pm) = Qm)
    (h2 : (if j = d + 1 ∨ k = d + 1 then D Pp + C β * Pp else D Pp) = Qp) :
    (1 + C β * xsP β (sv d j) (sv d k)) * Qm = Qp := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : P S →+* P S, ∀ f, s f = swapP d f :=
    ⟨(rename (Equiv.swap d (d + 1)) : P S →ₐ[S] P S).toRingHom, fun f => rfl⟩
  have hD' : ∀ f, (X d - X (d + 1)) * D f
      = (1 + C β * X (d + 1)) * f - (1 + C β * X d) * s f := by
    intro f
    have h := hD f
    unfold IsD at h
    rw [hs]
    linear_combination h
  have hne : (X d : P S) ≠ X (d + 1) := fun h => by
    have := X_injective h
    omega
  have hsX : ∀ i, s (X i) = X (sv d i) := by
    intro i
    rw [hs]
    unfold swapP
    rw [rename_X]
    congr 1
    all_goals simp [sv, Equiv.swap_apply_def]
  have hsC : s (C β) = C β := by
    rw [hs]
    unfold swapP
    exact rename_C _ _
  have hFs : ∀ i, s (1 + C β * X i) = 1 + C β * X (sv d i) := by
    intro i
    rw [map_add, map_one, map_mul, hsC, hsX]
  have hF : ∀ a b, 1 + C β * xsP β a b
      = if a = b then 1 + C β * X a else (1 + C β * X a) * (1 + C β * X b) := by
    intro a b
    unfold xsP
    split_ifs <;> ring
  have hxd : s (X d) = X (d + 1) := by rw [hsX]; try simp [sv]
  have hxe : s (X (d + 1)) = X d := by rw [hsX]; try simp [sv]
  by_cases hd : j = d ∨ k = d
  · by_cases he : j = d + 1 ∨ k = d + 1
    · exfalso; omega
    · have hj1 : j ≠ d + 1 := fun h => he (Or.inl h)
      have hk1 : k ≠ d + 1 := fun h => he (Or.inr h)
      obtain ⟨A, hA, hv, hw⟩ : ∃ A : P S, s A = A ∧
          1 + C β * xsP β j k = A * (1 + C β * X d) ∧
          1 + C β * xsP β (sv d j) (sv d k) = A * (1 + C β * X (d + 1)) := by
        by_cases hj : j = d
        · by_cases hk : k = d
          · have e1 : sv d j = d + 1 := by rw [hj]; try simp [sv]
            have e2 : sv d k = d + 1 := by rw [hk]; try simp [sv]
            have hjk' : j = k := by omega
            refine ⟨1, map_one s, ?_, ?_⟩
            · rw [hF, if_pos hjk', hj]; ring
            · rw [e1, e2, hF, if_pos rfl]; ring
          · have e1 : sv d j = d + 1 := by rw [hj]; try simp [sv]
            have e2 : sv d k = k := by simp [sv, hk, hk1]
            have hjk' : j ≠ k := by omega
            have hne2 : d + 1 ≠ k := by omega
            refine ⟨1 + C β * X k, by rw [hFs, e2], ?_, ?_⟩
            · rw [hF, if_neg hjk', hj]; ring
            · rw [e1, e2, hF, if_neg hne2]; ring
        · have hk : k = d := by omega
          have e1 : sv d j = j := by simp [sv, hj, hj1]
          have e2 : sv d k = d + 1 := by rw [hk]; try simp [sv]
          have hjk' : j ≠ k := by omega
          refine ⟨1 + C β * X j, by rw [hFs, e1], ?_, ?_⟩
          · rw [hF, if_neg hjk', hk]
          · rw [e1, e2, hF, if_neg hj1]
      rw [hw]
      exact marked_d (C β) (X d) (X (d + 1)) A hne D s hD' hA hxd hxe hsC
        Pm Pp Qm Qp (by rw [← hP, hv])
        (by rw [if_pos hd] at h1; exact h1)
        (by rw [if_neg he] at h2; exact h2)
  · have hj0 : j ≠ d := fun h => hd (Or.inl h)
    have hk0 : k ≠ d := fun h => hd (Or.inr h)
    by_cases he : j = d + 1 ∨ k = d + 1
    · obtain ⟨A, hA, hv, hw⟩ : ∃ A : P S, s A = A ∧
          1 + C β * xsP β j k = A * (1 + C β * X (d + 1)) ∧
          1 + C β * xsP β (sv d j) (sv d k) = A * (1 + C β * X d) := by
        by_cases hj : j = d + 1
        · by_cases hk : k = d + 1
          · have e1 : sv d j = d := by rw [hj]; try simp [sv]
            have e2 : sv d k = d := by rw [hk]; try simp [sv]
            have hjk' : j = k := by omega
            refine ⟨1, map_one s, ?_, ?_⟩
            · rw [hF, if_pos hjk', hj]; ring
            · rw [e1, e2, hF, if_pos rfl]; ring
          · have e1 : sv d j = d := by rw [hj]; try simp [sv]
            have e2 : sv d k = k := by simp [sv, hk0, hk]
            have hjk' : j ≠ k := by omega
            have hne2 : d ≠ k := by omega
            refine ⟨1 + C β * X k, by rw [hFs, e2], ?_, ?_⟩
            · rw [hF, if_neg hjk', hj]; ring
            · rw [e1, e2, hF, if_neg hne2]; ring
        · have hk : k = d + 1 := by omega
          have e1 : sv d j = j := by simp [sv, hj0, hj]
          have e2 : sv d k = d := by rw [hk]; try simp [sv]
          have hjk' : j ≠ k := by omega
          refine ⟨1 + C β * X j, by rw [hFs, e1], ?_, ?_⟩
          · rw [hF, if_neg hjk', hk]
          · rw [e1, e2, hF, if_neg hj0]
      rw [hw]
      exact marked_e (C β) (X d) (X (d + 1)) A hne D s hD' hA hxd hxe hsC
        Pm Pp Qm Qp (by rw [← hP, hv])
        (by rw [if_neg hd] at h1; exact h1)
        (by rw [if_pos he] at h2; exact h2)
    · have hj1 : j ≠ d + 1 := fun h => he (Or.inl h)
      have hk1 : k ≠ d + 1 := fun h => he (Or.inr h)
      have e1 : sv d j = j := by simp [sv, hj0, hj1]
      have e2 : sv d k = k := by simp [sv, hk0, hk1]
      have hA : s (1 + C β * xsP β j k) = 1 + C β * xsP β j k := by
        simp only [hF]
        split_ifs <;> simp only [map_mul, hFs, e1, e2]
      rw [e1, e2]
      exact far (C β) (X d) (X (d + 1)) _ hne D s hD' (by rw [e1, e2] at *; exact hA)
        hxd hxe hsC Pm Pp Qm Qp hP.symm
        (by rw [if_neg hd] at h1; exact h1)
        (by rw [if_neg he] at h2; exact h2)

#print axioms weight_step

end IG
