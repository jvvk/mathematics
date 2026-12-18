import LeanProofs.InvolutionGrothendieck.IGAdjBeta
import LeanProofs.InvolutionGrothendieck.IGPull

open IGF

namespace IG

def FilterAt (G : List Inv) (p t : ℕ) : List Inv :=
  G.filter fun g => decide (t < ev g p)

def ThresholdFace (N : ℕ) (v : Inv) (G : List Inv) (p t : ℕ) : Prop :=
  ∀ x ∈ Kset N v G, t < ev x p → x ∈ Kset N v (FilterAt G p t)

theorem Kset_mono_sub {N : ℕ} {v : Inv} {H G : List Inv}
    (h : ∀ g ∈ H, g ∈ G) : ∀ x ∈ Kset N v H, x ∈ Kset N v G := by
  intro x hx
  rw [mem_Kset] at hx ⊢
  obtain ⟨a, b, c⟩ := hx
  refine ⟨a, b, fun p q hp hq hn => c p q hp hq ?_⟩
  intro hm
  apply hn
  rw [mem_Rset_iff hp hq] at hm ⊢
  obtain ⟨g, hg, hne⟩ := hm
  exact ⟨g, h g hg, hne⟩

lemma b2_of_face {N d j : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hd : 1 ≤ d) (hn : d < N)
    (h1 : (d, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j))
    (h2 : (d+1, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j))
    (hg : HDesc N d v j = FilterAt (phiMinus N v j) d (ev v (d+1)))
    (ht : ThresholdFace N v (phiMinus N v j) d (ev v (d+1))) :
    Desc N d (Kset N v (HDesc N d v j)).toFinset = Desc N d (KmFin N v j) := by
  have hb := ev_range hv (by omega : 1 ≤ d + 1) (by omega : d + 1 ≤ N)
  ext x
  simp only [Desc, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hx, hdesc⟩
    refine ⟨?_, hdesc⟩
    rw [mem_KmFin_Kset]
    refine Kset_mono_sub (H := HDesc N d v j) ?_ x hx
    intro g hg'
    exact List.mem_of_mem_filter hg'
  · rintro ⟨hx, hdesc⟩
    have hx' : x ∈ Kset N v (phiMinus N v j) := (mem_KmFin_Kset).1 hx
    have c := (mem_Kset).1 hx'
    have e1 := c.2.2 d (ev v (d+1) - 1) (by omega) (by omega) h1
    have e2 := c.2.2 (d+1) (ev v (d+1) - 1) (by omega) (by omega) h2
    have s1 := crk_succ x d (ev v (d+1) - 1)
    have s2 := crk_succ v d (ev v (d+1) - 1)
    have hlt : ev v (d+1) - 1 < ev v (d+1) := by omega
    rw [if_pos hlt] at s2
    have hge : ev v (d+1) ≤ ev x (d+1) := by
      by_contra hc
      have hn' : ¬ (ev v (d+1) - 1 < ev x (d+1)) := by omega
      rw [if_neg hn'] at s1
      omega
    have htx : ev v (d+1) < ev x d := by omega
    refine ⟨?_, hdesc⟩
    rw [hg]
    exact ht x hx' htx

end IG

#print axioms IG.b2_of_face
