import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjBeta

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adjBeta_of_lifting {N d j : ℕ} {v : Inv}
    (hd1 : 1 ≤ d) (hd2 : d < N) (hv : v ∈ allInvs N)
    (hvd : ev v (d + 1) < ev v d)
    -- (R9b): ascending w ≤ descending x implies θ w ≤ x and w ≤ θ x
    (hR9b : ∀ w ∈ allInvs N, ∀ x ∈ allInvs N,
      ev w d < ev w (d + 1) → ev x (d + 1) < ev x d →
      (∀ p q, p ≤ N → q ≤ N → crk w p q ≤ crk x p q) →
      (∀ p q, p ≤ N → q ≤ N → crk (theta N d w) p q ≤ crk x p q) ∧
      (∀ p q, p ≤ N → q ≤ N → crk w p q ≤ crk (theta N d x) p q))
    -- rank monotonicity: θ x ≤ x for descending x
    (hmono : ∀ x ∈ allInvs N, ev x (d + 1) < ev x d →
      ∀ p q, p ≤ N → q ≤ N → crk (theta N d x) p q ≤ crk x p q)
    (hR : ∀ p q, p ≤ N → q ≤ N →
      ((p, q) ∈ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) ↔
        ((p, q) ∈ Rset N v (HDesc N d v j) ∨
          crk v p q ≠ crk (theta N d v) p q)))
    (hb1 : ∀ x ∈ allInvs N, ev x (d + 1) < ev x d →
      (∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q) →
      (∀ p q, p ≤ N → q ≤ N → (p, q) ∉ Rset N v (HDesc N d v j) →
        crk v p q = crk (theta N d v) p q → crk x p q = crk v p q) →
      x ∈ Kset N v (HDesc N d v j))
    (hb2 : Desc N d (Kset N v (HDesc N d v j)).toFinset = Desc N d (KmFin N v j))
    (halpha : ∀ u ∈ KmFin N (theta N d v) (sv d j), ev u d < ev u (d + 1) →
      theta N d u ∈ KmFin N (theta N d v) (sv d j)) :
    StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  have hthv : theta N d v ∈ allInvs N := theta_mem hv hd1 hd2
  have hasc : ev (theta N d v) d < ev (theta N d v) (d + 1) :=
    (theta_flip_desc hv hd1 hd2).1 hvd
  have hvw : ∀ p q, p ≤ N → q ≤ N → crk (theta N d v) p q ≤ crk v p q :=
    hmono v hv hvd
  have hlift : ∀ x ∈ allInvs N, ev x (d + 1) < ev x d →
      (∀ p q, p ≤ N → q ≤ N → crk (theta N d v) p q ≤ crk x p q) →
      ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q := by
    intro x hx hxd h p q hp hq
    have := (hR9b _ hthv x hx hasc hxd h).1 p q hp hq
    rwa [theta_invol hv hd1 hd2] at this
  have hDesc : Desc N d (KmFin N v j) = Desc N d (KmFin N (theta N d v) (sv d j)) := by
    ext x
    constructor
    · intro hx
      unfold Desc at hx
      obtain ⟨hxT, hxd⟩ := Finset.mem_filter.1 hx
      have h2 : x ∈ Desc N d (KmFin N v j) := by
        unfold Desc; exact Finset.mem_filter.2 ⟨hxT, hxd⟩
      rw [← hb2] at h2
      unfold Desc at h2
      obtain ⟨hk, _⟩ := Finset.mem_filter.1 h2
      have hk' := List.mem_toFinset.1 hk
      rw [mem_Kset] at hk'
      obtain ⟨hxA, hdom, heq⟩ := hk'
      unfold Desc
      refine Finset.mem_filter.2 ⟨mem_KmFin_Kset.2 ?_, hxd⟩
      rw [mem_Kset]
      refine ⟨hxA, fun p q hp hq => (hvw p q hp hq).trans (hdom p q hp hq),
        fun p q hp hq hn => ?_⟩
      have hn1 : (p, q) ∉ Rset N v (HDesc N d v j) :=
        fun h => hn ((hR p q hp hq).2 (Or.inl h))
      have hn2 : ¬ crk v p q ≠ crk (theta N d v) p q :=
        fun h => hn ((hR p q hp hq).2 (Or.inr h))
      have e1 := heq p q hp hq hn1
      have hc : crk v p q = crk (theta N d v) p q := not_not.1 hn2
      omega
    · intro hx
      unfold Desc at hx
      obtain ⟨hxU, hxd⟩ := Finset.mem_filter.1 hx
      have hk := mem_KmFin_Kset.1 hxU
      rw [mem_Kset] at hk
      obtain ⟨hxA, hdom, heq⟩ := hk
      have hvx := hlift x hxA hxd hdom
      have hK : x ∈ Kset N v (HDesc N d v j) := by
        refine hb1 x hxA hxd hvx (fun p q hp hq hn hc => ?_)
        have hn' : (p, q) ∉ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) := by
          intro h
          rcases (hR p q hp hq).1 h with h | h
          · exact hn h
          · exact h hc
        exact (heq p q hp hq hn').trans hc.symm
      have h2 : x ∈ Desc N d (Kset N v (HDesc N d v j)).toFinset := by
        unfold Desc; exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hK, hxd⟩
      rw [hb2] at h2
      exact h2
  have hU : ∀ u ∈ KmFin N (theta N d v) (sv d j), u ∈ allInvs N := by
    intro u hu
    have hk := mem_KmFin_Kset.1 hu
    rw [mem_Kset] at hk
    exact hk.1
  have hflip : ∀ x ∈ allInvs N,
      ev (theta N d x) (d + 1) < ev (theta N d x) d ↔ ev x d < ev x (d + 1) :=
    fun x hx => (theta_flip_asc hx hd1 hd2).symm
  have hst : ∀ u ∈ KmFin N (theta N d v) (sv d j),
      theta N d u ∈ KmFin N (theta N d v) (sv d j) := by
    intro u hu
    have hA := hU u hu
    rcases lt_trichotomy (ev u d) (ev u (d + 1)) with h | h | h
    · exact halpha u hu h
    · exfalso
      have := ev_inj hA hd1 (by omega) (by omega) (by omega) h
      omega
    · have hk := mem_KmFin_Kset.1 hu
      have hk2 := hk
      rw [mem_Kset] at hk2
      obtain ⟨hxA, hdom, _⟩ := hk2
      have h1 : ∀ p q, p ≤ N → q ≤ N →
          crk (theta N d v) p q ≤ crk (theta N d u) p q :=
        (hR9b _ hthv u hxA hasc h hdom).2
      exact mem_KmFin_Kset.2
        (Kset_convex (v := theta N d v) (u := theta N d u) (x := u)
          (theta_mem hxA hd1 hd2) h1 (hmono u hxA h) hk)
  exact stepTDb_of_sets hd1 hd2 hU hflip hst hDesc

#print axioms adjBeta_of_lifting

end IG
