import LeanProofs.InvolutionGrothendieck.IGWindows
open IGF
namespace IG

theorem mark_survives {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) {i : ℕ} (hi : FreeRise v j i) : (ev v (d+1) < ev (tau v i j) d ↔ Survives v d j k i) := by
  have hA' := hA
  obtain ⟨hnN, hv, hfx, hj1, hjk, hkn, hvj⟩ := hA'
  have hkN : k ≤ N := by omega
  have hi' := hi
  obtain ⟨hi1, hij, hlt, hblk⟩ := hi
  rcases hjk.eq_or_lt with h | h
  · cases h
    have hdj : d = j := by rcases hm with h | h <;> exact h.symm
    have hf := fixed_rank hv hi1 hij (by omega) hvj (by omega)
    cases hdj
    rw [hf.1, lt_min_iff]
    unfold Survives
    constructor
    · rintro ⟨a, b⟩
      exact ⟨hi', fun _ => b, fun _ => a⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨h2 rfl, h1 rfl⟩
  · obtain ⟨h1, h2, -⟩ := arc_data hv h hkN hvj hi'
    rcases hm with hm | hm
    · have hkd : k ≠ d := by omega
      have this : ev (tau v i j) d = markJ v i j := by rw [← hm]; exact h2
      have key : ev v (d+1) < markJ v i j ↔ ev v (d+1) < ev v i := by
        unfold markJ
        split_ifs with hc
        · exact Iff.rfl
        · push_neg at hc
          obtain ⟨hc1, hc2⟩ := hc
          constructor
          · intro hb
            by_contra hnb
            push_neg at hnb
            have hcj : ev v i ≠ j := by
              intro e
              have h3 := ev_invol hv hi1 (by omega : i ≤ N)
              rw [e] at h3
              omega
            have h3 := ev_invol hv (a:=d+1) (by omega) hn
            have hiN := ev_invol hv hi1 (by omega : i ≤ N)
            have hne : ev v i ≠ ev v (d+1) := by
              intro hh
              rw [hh] at hiN
              omega
            exact hblk (ev v (d+1)) (by omega) hb ⟨by omega,by omega⟩
          · exact fun hh => by omega
      rw [this, key]
      exact ⟨fun hb => ⟨hi',fun _ => hb,fun h' => False.elim (hkd h')⟩,fun hs => hs.2.1 hm⟩
    · have hne : j ≠ d := by omega
      have hh : ev (tau v i j) d = i := by rw [← hm]; exact h1
      rw [hh]
      exact ⟨fun hb => ⟨hi',fun h' => False.elim (hne h'),fun _ => hb⟩,fun hs => hs.2.2 hm⟩

theorem surv_region {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) {p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (HDesc N d v j) ↔ SurvRegion v d j k p q := by
  rw [hdesc_filter hA hd hn hm he hF, mem_Rset_iff hp hq]
  have supp := fun {i} (hi : FreeRise v j i) => all_support hA.2.1 hA.2.2.2.2.1
    (hA.2.2.2.2.2.1.trans hA.1.le) hA.2.2.2.2.2.2 hi p q hp
  simp only [FilterAt, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨g,⟨hg,hg'⟩,hne⟩
    obtain ⟨i,hi,rfl⟩ := (mem_phiMinus_free hF hA g).1 hg
    have h := (freeIn_iff_freeRise v i j).1 hi
    exact ⟨i,(mark_survives hA hd hn hm he hF h).1 hg', (supp h).1 hne⟩
  · rintro ⟨i,hs,hw⟩
    exact ⟨tau v i j,⟨(mem_phiMinus_free hF hA _).2 ⟨i,(freeIn_iff_freeRise v i j).2 hs.1,rfl⟩,
      (mark_survives hA hd hn hm he hF hs.1).2 hs⟩,(supp hs.1).2 hw⟩
#print axioms surv_region
end IG
