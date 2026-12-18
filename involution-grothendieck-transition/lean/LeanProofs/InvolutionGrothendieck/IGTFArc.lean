import LeanProofs.InvolutionGrothendieck.IGEarlyJ
import LeanProofs.InvolutionGrothendieck.IGLateJ
import LeanProofs.InvolutionGrothendieck.IGRetainK

namespace IG
open IGF

theorem tf_arc {n N j k r t : ℕ} {v : Inv} (hA : Admissible n N v j k) (hF : FreeLaw N)
    (hjk : j < k) (hr : r = j ∨ r = k) :
    ThresholdFace N v (phiMinus N v j) r t := by
  have hA' := hA
  obtain ⟨hnN, hv, hfree, hj1, hjk', hkn, hvj⟩ := hA'
  intro x hx ht
  obtain ⟨hxA, hdom, heq⟩ := mem_Kset.mp hx
  have hkN : k ≤ N := by omega
  have D : FaceData N j k v x :=
    ⟨hv, hxA, hj1, by omega, hjk, hkN, hvj, hdom,
      fun p q hp hq h1 h2 => heq p q hp hq
        (fun hm => ((staircase hA hF hjk hp hq).1 hm).elim h1 h2)⟩
  have hloc : ∀ p q, p ≤ N → q ≤ N → inD v j p q → crk v p q < crk x p q →
      (p, q) ∈ Rset N v (FilterAt (phiMinus N v j) r t) := by
    intro p q hp hq h inc
    have hcomm : ∃ a, FreeRise v j a ∧ t < ev (tau v a j) r ∧
        ((a ≤ p ∧ p < j ∧ ev v a ≤ q ∧ q < k) ∨ (ev v a ≤ p ∧ p < k ∧ a ≤ q ∧ q < j)) := by
      have h' := h
      obtain ⟨a0, _, h1, h2, h3, h4⟩ := h'
      rw [hvj] at h4
      rcases hr with hr | hr
      · rw [hr] at ht ⊢
        obtain ⟨a, ha, hta, hc⟩ : Retained v j k p q t := by
          by_cases htj : t < j
          · exact early_j D h2 h4 inc ht htj
          · exact late_j D h2 h4 inc ht (by omega)
        refine ⟨a, ha, ?_, hc⟩
        rw [(arc_data hv hjk hkN hvj ha).2.1]
        exact hta
      · rw [hr] at ht ⊢
        obtain ⟨a, ha, hta, hc⟩ := retain_k D h inc ht
        refine ⟨a, ha, ?_, hc⟩
        rw [(arc_data hv hjk hkN hvj ha).1]
        exact hta
    obtain ⟨a, ha, hta, hc⟩ := hcomm
    have hmem : tau v a j ∈ FilterAt (phiMinus N v j) r t := by
      unfold FilterAt
      rw [List.mem_filter]
      exact ⟨(mem_phiMinus_free hF hA (tau v a j)).2 ⟨a, (freeIn_iff_freeRise v a j).2 ha, rfl⟩,
        by simpa using hta⟩
    rw [mem_Rset_iff hp hq]
    exact ⟨_, hmem, ((arc_data hv hjk hkN hvj ha).2.2 p q hp).2 hc⟩
  refine mem_Kset.mpr ⟨hxA, hdom, ?_⟩
  intro p q hp hq hn
  by_contra hne
  have hlt : crk v p q < crk x p q :=
    lt_of_le_of_ne (hdom p q hp hq) (fun e => hne e.symm)
  have hR : (p, q) ∈ Rset N v (phiMinus N v j) := by
    by_contra hn2
    exact hne (heq p q hp hq hn2)
  rcases (staircase hA hF hjk hp hq).1 hR with h | h
  · exact hn (hloc p q hp hq h hlt)
  · have s1 := crk_symm hv p hp q hq
    have s2 := crk_symm hxA p hp q hq
    have inc' : crk v q p < crk x q p := by omega
    have h2 := hloc q p hq hp h inc'
    obtain ⟨g, hg, hgne⟩ := (mem_Rset_iff hq hp).1 h2
    apply hn
    rw [mem_Rset_iff hp hq]
    refine ⟨g, hg, ?_⟩
    have hgG : g ∈ phiMinus N v j := List.mem_of_mem_filter hg
    obtain ⟨i, hi, hgi⟩ := (mem_phiMinus_free hF hA g).1 hgG
    have hi' := (freeIn_iff_freeRise v i j).1 hi
    have ad := arc_data hv hjk hkN hvj hi'
    rw [hgi] at ad
    have c1 := (ad.2.2 q p hq).1 hgne
    exact (ad.2.2 p q hp).2 (by rcases c1 with ⟨a,b,c,d⟩|⟨a,b,c,d⟩; exact Or.inr ⟨c,d,a,b⟩; exact Or.inl ⟨c,d,a,b⟩)

#print axioms tf_arc

end IG
