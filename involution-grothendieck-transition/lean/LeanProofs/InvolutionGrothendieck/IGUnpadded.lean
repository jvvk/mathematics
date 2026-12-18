import LeanProofs.InvolutionGrothendieck.IGAdjMinusAll
open IGF
namespace IG

/-- The finite host may end at the marked support bound. Useful for order reversal. -/
def ClosedMark (n N : ℕ) (y : Inv) (j k : ℕ) : Prop :=
  n < N+1 ∧ y ∈ allInvs N ∧ (∀ i, n < i → i ≤ N → ev y i = i) ∧
    1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ ev y j = k

set_option maxHeartbeats 4000000

theorem adm_ev_k_closed {n N : ℕ} {y : Inv} {j k : ℕ} (hA : ClosedMark n N y j k) :
    ev y k = j := by
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have h := gen_ev_invol hy hj1 (by omega)
  rw [hev] at h
  exact h

theorem move_of_closed {n N d j k : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1)
    (hW : ClosedMark n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d+1) < ev v d) : Move N d j k v (theta N d v) ∧ susL N d v ≠ v := by
  obtain ⟨hnN, hv, hfix, hj1, hjk, hkn, hvj⟩ := hA
  have hvk : ev v k = j := adm_ev_k_closed (n:=n) (N:=N) ⟨hnN, hv, hfix, hj1, hjk, hkn, hvj⟩
  have hevd : ev v d = k ∨ ev v d = j := by
    rcases hm with h | h
    · left; rw [← h]; exact hvj
    · right; rw [← h]; exact hvk
  have h1 : ev v d ≠ d + 1 := by
    rcases hevd with h | h
    · rw [h]; exact he.2
    · rw [h]; exact he.1
  have h2 : ev v d = d → ev v (d+1) ≠ d + 1 := by
    intro h; omega
  have hne : v ≠ susL N d v := ne_susL_of_cases hv hd hn h1 h2
  have hne' : susL N d v ≠ v := Ne.symm hne
  have hth : theta N d v = susL N d v := theta_eq_of_ne hne'
  have hbi : ev v (ev v (d+1)) = d+1 := ev_invol hv (by omega) (by omega)
  refine ⟨?_, hne'⟩
  exact
  { hv := hv
    hd := hd
    hn := hn
    hj := hj1
    hjk := hjk
    hk := by omega
    hm := hm
    he := he
    hvj := hvj
    hvk := hvk
    hwj := hW.2.2.2.2.2.2
    desc := hvd
    hwd := by rw [hth]; exact (ev_susL_d hd hn).1
    low := by
      intro i hi1 hid
      rw [hth, ev_susL (by omega) (by omega)]
      have : sv d i = i := by
        unfold sv
        rw [if_neg (by omega), if_neg (by omega)]
      rw [this]
    nd := by
      intro i hi1 hij h
      have := ev_invol (N := N) hv hi1 (by omega)
      rw [h] at this
      rcases hm with hm | hm <;> rcases hevd with he' | he' <;> omega
    hbi := hbi
    hb := (ev_range hv (a:=d+1) (by omega) hn).1
    hbd := by
      intro h
      rw [h] at hbi
      exact h1 hbi }

theorem mem_phiMinus_free_closed {n N : ℕ} {y : Inv} {j k : ℕ} (hF : FreeLaw N)
    (hA : ClosedMark n N y j k) (v : Inv) :
    v ∈ phiMinus N y j ↔ ∃ i, FreeIn y i j ∧ tau y i j = v := by
  obtain ⟨hn, hy, _, hj1, hjk, hkn, hev⟩ := hA
  have key : ∀ i, 1 ≤ i → i < j →
      (linv N (tau y i j) = linv N y + 1 ↔ FreeIn y i j) :=
    fun i h1 h2 => hF.1 y hy i j h1 h2 (by omega) (by rw [hev]; exact hjk)
  unfold phiMinus
  rw [List.mem_dedup, List.mem_filter, List.mem_map]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hl⟩
    rw [mem_idx_lt] at hi
    exact ⟨i, (key i hi.1 hi.2.2).1 hl, rfl⟩
  · rintro ⟨i, hf, rfl⟩
    have h1 : 1 ≤ i := hf.1
    have h2 : i < j := hf.2.1
    exact ⟨⟨i, (mem_idx_lt N j i).2 ⟨h1, by omega, h2⟩, rfl⟩, (key i h1 h2).2 hf⟩

theorem hdesc_filter_closed {n N d j k : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) :
 HDesc N d v j = FilterAt (phiMinus N v j) d (ev v (d+1)) := by
  unfold HDesc FilterAt
  apply List.filter_congr
  intro g hg
  obtain ⟨i, hfi, hg'⟩ := (mem_phiMinus_free_closed hF hA g).1 hg
  subst hg'
  obtain ⟨hnN, hv, hbig, hj1, hjk, hkn, hvj⟩ := hA
  obtain ⟨hi1, hij, hlt, _⟩ := hfi
  have hjd : j ≤ d := by omega
  by_cases hc : ev v i = d + 1
  · have hkd : k ≠ d := by
      intro h
      rw [hvj] at hlt
      omega
    have hjd' : j = d := by omega
    subst hjd'
    have hk : j + 1 < k := by
      rw [hvj] at hlt
      omega
    obtain ⟨h1, h2⟩ := arc_six (N := N) (i := i) (d := j) (k := k) hv hi1 hij hk (by omega) hc hvj
    have hev : ev v (j+1) = i := by
      have := ev_invol hv hi1 (by omega : i ≤ N)
      rw [hc] at this
      exact this
    rw [h1, h2, hev]
    have : i < j + 1 := by omega
    simp [this]
  · have hoff : ev (tau v i j) (d+1) = ev v (d+1) :=
      tau_ev_off hv (by omega) (by omega) (by omega) (by omega) (fun h => hc h.symm)
        (by rw [hvj]; exact fun h => he.2 h.symm)
    rw [hoff]

theorem adjBeta_local_closed {n N d j k : ℕ} {v : Inv}
    (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hW : ClosedMark n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d + 1) < ev v d)
    (hR : ∀ p q, p ≤ N → q ≤ N →
      ((p, q) ∈ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) ↔
        ((p, q) ∈ Rset N v (HDesc N d v j) ∨
          crk v p q ≠ crk (theta N d v) p q)))
    (hprof : RowProfile N d (theta N d v) (phiMinus N (theta N d v) (sv d j)))
    (hgap : GapProfile N d v (HDesc N d v j))
    (h1 : (d, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j))
    (h2 : (d+1, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j))
    (ht : ThresholdFace N v (phiMinus N v j) d (ev v (d+1))) :
    StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  have key : ∀ {y : Inv} {a b : ℕ}, ClosedMark n N y a b → ∀ g ∈ phiMinus N y a, g ∈ allInvs N := by
    intro y a b hy g hg
    rw [mem_phiMinus_free_closed hF hy] at hg
    obtain ⟨i, hfi, rfl⟩ := hg
    have haN : a ≤ N := le_trans (le_trans hy.2.2.2.2.1 hy.2.2.2.2.2.1) (Nat.le_of_lt_succ hy.1)
    exact tau_mem hy.2.1 hfi.1 hfi.2.1 haN
  have hv : v ∈ allInvs N := hA.2.1
  have hdesc := hdesc_filter_closed hA hd hn hm he hF
  have hphi := key hA
  have hH : ∀ g ∈ HDesc N d v j, g ∈ allInvs N := by
    intro g hg
    rw [hdesc] at hg
    unfold FilterAt at hg
    exact hphi g (List.mem_of_mem_filter hg)
  refine adjBeta_of_lifting hd hn hv hvd (lift_rank hd hn)
    (fun x hx hdx p q hp hq => crk_theta_le_desc hx hd hn hdx hp hq)
    hR
    (fun x hx hdx hdom heq => remove_cross hd hn hv hx hH hvd hgap hdom heq)
    (b2_of_face hv hd hn h1 h2 hdesc ht) ?_
  intro u hu ha
  rw [mem_KmFin_Kset] at hu ⊢
  exact alpha_pair hW.2.1 (key hW) hd hn hprof hu ha

theorem beta_cells_closed {n N d j k p : ℕ} {v : Inv}
    (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hvd : ev v (d+1) < ev v d) (hp : d ≤ p) (hpe : p ≤ d+1) :
    (p, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j) := by
  have hv := hA.2.1
  have hb := ev_range hv (by omega : 1 ≤ d+1) (by omega : d+1 ≤ N)
  intro hu
  obtain ⟨g, hg, hne⟩ := (mem_Rset_iff (by omega) (by omega)).1 hu
  obtain ⟨i, hi, rfl⟩ := (mem_phiMinus_free_closed hF hA g).1 hg
  have hvk := adm_ev_k_closed hA
  obtain ⟨hnN, _, _, hj1, hjk, hkn, hvj⟩ := hA
  obtain ⟨hi1, hij, hlt, hfree⟩ := hi
  rw [hvj] at hlt
  have ht := tau_mem hv hi1 hij (by omega)
  apply hne
  by_cases hkd : k = d
  · refine crk_desc_eq (d := d-1) ht hv ?_ (by omega) (N-p) p (by omega) (by omega)
    intro a ha haN
    exact tau_ev_off hv (by omega) haN (by omega) (by omega) (by omega) (by omega)
  · have hjd : j = d := hm.resolve_right hkd
    rw [hjd] at hij hvj hfree hvk ht ⊢
    have htk := mark_value hv hi1 hij (by omega : d < k) (by omega) hvj hlt
    have hti := ev_invol ht (a := k) (by omega) (by omega)
    rw [htk] at hti
    refine face_cells hv ht hi1 hij (by omega) (by omega) hb.1 (by omega) hlt hp hpe
      rfl hvj hvk (ev_invol hv hi1 (by omega)) hti htk ?_ ?_ ?_
    · intro hc
      exact arc_six_general hv hi1 hij hc hlt (by omega) rfl hvj
    · intro a ha hN h1 h2 h3 h4
      exact tau_ev_off hv ha hN h1 h2 h3 (by omega)
    · intro hib hbd
      have hbv := ev_invol hv (a := d+1) (by omega) (by omega)
      by_contra hc
      apply hfree
      refine ⟨ev v (d+1), hib, ?_, ?_, ?_⟩
      · by_contra h
        have e : ev v (d+1) = d := by omega
        rw [e, hvj] at hbv
        omega
      · have hne : ev v i ≠ d+1 := by
          intro eq
          have h := ev_invol hv hi1 (by omega)
          rw [eq] at h
          omega
        omega
      · omega

theorem adjBeta_of_profiles_closed {n N d j k : ℕ} {v : Inv}
    (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hW : ClosedMark n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d + 1) < ev v d)
    (hR : ∀ p q, p ≤ N → q ≤ N →
      ((p, q) ∈ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) ↔
        ((p, q) ∈ Rset N v (HDesc N d v j) ∨
          crk v p q ≠ crk (theta N d v) p q)))
    (hprof : RowProfile N d (theta N d v) (phiMinus N (theta N d v) (sv d j)))
    (hgap : GapProfile N d v (HDesc N d v j))
    (ht : ThresholdFace N v (phiMinus N v j) d (ev v (d+1))) :
    StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  exact adjBeta_local_closed hA hd hn hm he hF hW hvd hR hprof hgap
    (beta_cells_closed hA hd hn hm he hF hvd le_rfl (by omega))
    (beta_cells_closed hA hd hn hm he hF hvd (by omega) le_rfl) ht

theorem all_boxes_closed {n N j k p q : ℕ} {v : Inv} (ha : ClosedMark n N v j k)
    (hf : FreeLaw N) (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (phiMinus N v j) ↔ inD v j p q ∨ inD v j q p := by
  have hv := ha.2.1
  have hvj := ha.2.2.2.2.2.2
  have hk := ha.2.2.2.2.2.1.trans (Nat.le_of_lt_succ ha.1)
  rw [mem_Rset_iff hp hq]
  constructor
  · rintro ⟨g,hg,hne⟩
    obtain ⟨i,hi,rfl⟩ := (mem_phiMinus_free_closed hf ha g).1 hg
    have h := (freeIn_iff_freeRise v i j).1 hi
    rcases ((all_support hv ha.2.2.2.2.1 hk hvj h) p q hp).1 hne with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact Or.inl ⟨i,h,a,b,c,by omega⟩
    · exact Or.inr ⟨i,h,c,d,a,by omega⟩
  · rintro (⟨i,h,a,b,c,d⟩|⟨i,h,a,b,c,d⟩)
    all_goals
      refine ⟨tau v i j,(mem_phiMinus_free_closed hf ha _).2 ⟨i,(freeIn_iff_freeRise v i j).2 h,rfl⟩,?_⟩
      apply ((all_support hv ha.2.2.2.2.1 hk hvj h) p q hp).2
      omega

theorem window_set_closed {n N j k p q : ℕ} {v : Inv}
    (hA : ClosedMark n N v j k) (hF : FreeLaw N) (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (phiMinus N v j) ↔ ∃ i, FreeRise v j i ∧ Window i (ev v i) j k p q := by
  rw [all_boxes_closed hA hF hp hq]
  unfold inD Window
  rw [hA.2.2.2.2.2.2]
  constructor
  · rintro (⟨i,h,a,b,c,f⟩|⟨i,h,a,b,c,f⟩)
    · exact ⟨i,h,Or.inl ⟨a,b,c,f⟩⟩
    · exact ⟨i,h,Or.inr ⟨c,f,a,b⟩⟩
  · rintro ⟨i,h,⟨a,b,c,f⟩|⟨a,b,c,f⟩⟩
    · exact Or.inl ⟨i,h,a,b,c,f⟩
    · exact Or.inr ⟨i,h,c,f,a,b⟩

theorem mark_survives_closed {n N d j k : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) {i : ℕ} (hi : FreeRise v j i) : (ev v (d+1) < ev (tau v i j) d ↔ Survives v d j k i) := by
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

theorem surv_region_closed {n N d j k : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) {p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (HDesc N d v j) ↔ SurvRegion v d j k p q := by
  rw [hdesc_filter_closed hA hd hn hm he hF, mem_Rset_iff hp hq]
  have supp := fun {i} (hi : FreeRise v j i) => all_support hA.2.1 hA.2.2.2.2.1
    (hA.2.2.2.2.2.1.trans (Nat.le_of_lt_succ hA.1)) hA.2.2.2.2.2.2 hi p q hp
  simp only [FilterAt, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨g,⟨hg,hg'⟩,hne⟩
    obtain ⟨i,hi,rfl⟩ := (mem_phiMinus_free_closed hF hA g).1 hg
    have h := (freeIn_iff_freeRise v i j).1 hi
    exact ⟨i,(mark_survives_closed hA hd hn hm he hF h).1 hg', (supp h).1 hne⟩
  · rintro ⟨i,hs,hw⟩
    exact ⟨tau v i j,⟨(mem_phiMinus_free_closed hF hA _).2 ⟨i,(freeIn_iff_freeRise v i j).2 hs.1,rfl⟩,
      (mark_survives_closed hA hd hn hm he hF hs.1).2 hs⟩,(supp hs.1).2 hw⟩

theorem box_rows_closed {n N d j k : ℕ} {w : Inv} (hA : ClosedMark n N w j k) (hF : FreeLaw N)
    (hd : 1 ≤ d) (hn : d < N) (hm : j = d+1 ∨ k = d+1) (hne : j ≠ d ∧ k ≠ d)
    (hasc : ev w d < ev w (d+1)) : RowProfile N d w (phiMinus N w j) := by
  intro q hq hnot
  have hN : d ≤ N := by omega
  have hA2 := hA
  obtain ⟨hnN, hw, hfix, hj1, hjk, hkn, hevj⟩ := hA2
  obtain ⟨hj, hk⟩ := hne
  have hiff : ∀ p, p ≤ N → ((p,q) ∈ Rset N w (phiMinus N w j) ↔
      inD w j p q ∨ inD w j q p) := fun _ hp => all_boxes_closed hA hF hp hq
  rw [hiff d hN] at hnot
  have hevk : ev w k = j := by
    rw [← hevj]; exact ev_invol hw hj1 (by omega)
  have he : (j = d+1 ∧ ev w (d+1) = k) ∨ (k = d+1 ∧ ev w (d+1) = j) := by exact hm.imp (fun e => ⟨e, by rw [← e, hevj]⟩) (fun e => ⟨e, by rw [← e, hevk]⟩)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h1,h2⟩
    apply hnot
    rcases he with ⟨e,h⟩|⟨e,h⟩
    · exact Or.inl ⟨d,⟨hd,by omega,by omega,fun s a b => by omega⟩,le_rfl,by omega,h1,by omega⟩
    · have hr := ev_range hw hd hN
      have hi := ev_invol hw hd hN
      exact Or.inr ⟨ev w d,⟨hr.1, by omega, by omega,fun s a b c => by omega⟩,h1,by omega,hi.le,by omega⟩
  · intro hq' h
    rcases (hiff _ hn).1 h with ⟨i,_,a,b,c,f⟩|⟨i,_,a,b,c,f⟩ <;> omega
  · intro hq' h
    apply hnot
    rcases (hiff _ (by omega)).1 h with ⟨i,hi,a,b,c,f⟩|⟨i,hi,a,b,c,f⟩
    · exact Or.inl ⟨i,hi,by omega,by omega,c,f⟩
    · exact Or.inr ⟨i,hi,a,b,by omega,by omega⟩

theorem gap_all_closed {n N d j k : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) (hvd : ev v (d+1) < ev v d) : GapProfile N d v (HDesc N d v j) := by
  have hnN := hA.1
  have hv := hA.2.1
  have hjk := hA.2.2.2.2.1
  have hkn := hA.2.2.2.2.2.1
  have hvj := hA.2.2.2.2.2.2
  have hkN : k ≤ N := by omega
  have sr : ∀ p q, p ≤ N → q ≤ N →
      ((p,q) ∈ Rset N v (HDesc N d v j) ↔ SurvRegion v d j k p q) :=
    fun p q hp hq => surv_region_closed hA hd hn hm he hF hp hq
  constructor
  · intro q hq hqd hnot _
    by_contra hcon
    push_neg at hcon
    exact surv_gap hv hd hn hjk hkN hm he hvj
      ((sr d q (by omega) hq).not.mp hnot)
      ((sr _ _ (by omega) hq).mp hcon.2)
      ((sr _ _ (by omega) hq).mp hcon.1)
  · intro hnot _
    by_cases hb : ev v (d+1) ≤ d
    · right
      refine ⟨hb, ?_⟩
      rw [sr d (d+1) (by omega) (by omega)]
      rintro ⟨i, ⟨_, h2, h3⟩, hw⟩
      rcases hw with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
    · left
      refine ⟨by omega, ?_⟩
      rw [sr d (d-1) (by omega) (by omega)]
      rintro ⟨i, ⟨_, h2, h3⟩, hw⟩
      rcases hw with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega

theorem tf_fixed_closed {n N j t : ℕ} {v : Inv} (hA : ClosedMark n N v j j) (hF : FreeLaw N)
    (ht : t < j) : ThresholdFace N v (phiMinus N v j) j t := by
  have hA0 := hA
  obtain ⟨hnN, hv, hfa, h1j, hjk, hkn, hfix⟩ := hA0
  have hjN : j ≤ N := by omega
  intro x hx htx
  obtain ⟨hxA, hdom, hres⟩ := mem_Kset.1 hx
  have heq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → crk x p q = crk v p q := by
    intro p q hp hq hnd
    apply hres p q hp hq
    intro hmem
    obtain ⟨g, hg, hne⟩ := (mem_Rset_iff hp hq).1 hmem
    obtain ⟨i, hfi, rfl⟩ := (mem_phiMinus_free_closed hF hA g).1 hg
    have hfr := (freeIn_iff_freeRise v i j).1 hfi
    obtain ⟨hi1, hij, hlt, _⟩ := hfi
    rw [hfix] at hlt
    have hiN : i ≤ N := by omega
    have := (fixed_rank hv hi1 hij hjN hfix hlt).2 p q hp
    have h2 := this.1 hne
    rcases h2 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exact hnd ⟨i, hfr, a1, a2, a3, by rw [hfix]; exact a4⟩
    · have hp2 := free_partner hv hjN hfix hfr
      refine hnd ⟨ev v i, hp2, a1, a2, ?_, by rw [hfix]; exact a4⟩
      rw [ev_invol hv hi1 hiN]; exact a3
  have hloc : ∀ a, 1 ≤ a → a ≤ N → a ≠ j → ev x a ≠ ev v a → FreeRise v j a := by
    intro a ha1 haN haj hne
    by_contra hnf
    exact hne (row_locality hv h1j hjN ha1 haN haj hnf heq)
  have htl := tf_low hv hxA hjN ht hfix htx hdom hloc
  refine mem_Kset.2 ⟨hxA, hdom, ?_⟩
  intro p q hp hq hnot
  by_contra hne
  have hlt : crk v p q < crk x p q := lt_of_le_of_ne (hdom p q hp hq) (fun h => hne h.symm)
  have hind : inD v j p q := by
    by_contra hnd
    exact hne (heq p q hp hq hnd)
  obtain ⟨a, _, _, hpj, _, hqj⟩ := hind
  rw [hfix] at hqj
  obtain ⟨i, hi1, hip, hvi, hxi⟩ := crk_change hlt
  have hiN : i ≤ N := by omega
  have hfr : FreeRise v j i :=
    hloc i hi1 hiN (by omega) (by omega)
  have hit : t < i := by
    by_contra h
    have := htl i hi1 (by omega)
    omega
  have hvt : t < ev v i := by
    by_contra h
    have hr := ev_range hv hi1 hiN
    have h1 := htl (ev v i) hr.1 (by omega)
    rw [ev_invol hv hi1 hiN] at h1
    have h2 := ev_invol hxA (a := ev v i) hr.1 hr.2
    rw [h1] at h2
    omega
  have hmemG : tau v i j ∈ phiMinus N v j :=
    (mem_phiMinus_free_closed hF hA _).2 ⟨i, (freeIn_iff_freeRise v i j).2 hfr, rfl⟩
  have hlt2 : ev v i < j := by
    have := hfr.2.2.1
    rw [hfix] at this
    exact this
  have hfx := fixed_rank hv hi1 hfr.2.1 hjN hfix hlt2
  have hgt : t < ev (tau v i j) j := by
    rw [hfx.1]; exact lt_min hit hvt
  have hmem : tau v i j ∈ FilterAt (phiMinus N v j) j t := by
    unfold FilterAt
    exact List.mem_filter.2 ⟨hmemG, decide_eq_true hgt⟩
  have hdiff : crk (tau v i j) p q ≠ crk v p q :=
    (hfx.2 p q hp).2 (Or.inl ⟨hip, hpj, hvi, hqj⟩)
  exact hnot ((mem_Rset_iff hp hq).2 ⟨_, hmem, hdiff⟩)

theorem staircase_closed {n N j k p q : ℕ} {v : Inv} (ha : ClosedMark n N v j k)
    (hf : FreeLaw N) (hjk : j < k) (hp : p ≤ N) (hq : q ≤ N) :
    (p,q) ∈ Rset N v (phiMinus N v j) ↔ inD v j p q ∨ inD v j q p := by
  have hv := ha.2.1
  have hvj := ha.2.2.2.2.2.2
  have hk := ha.2.2.2.2.2.1.trans (Nat.le_of_lt_succ ha.1)
  rw [mem_Rset_iff hp hq]
  constructor
  · rintro ⟨g,hg,hne⟩
    obtain ⟨i,hi,rfl⟩ := (mem_phiMinus_free_closed hf ha g).1 hg
    have h := (freeIn_iff_freeRise v i j).1 hi
    rcases ((arc_data hv hjk hk hvj h).2.2 p q hp).1 hne with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact Or.inl ⟨i,h,a,b,c,by omega⟩
    · exact Or.inr ⟨i,h,c,d,a,by omega⟩
  · rintro (⟨i,h,a,b,c,d⟩|⟨i,h,a,b,c,d⟩)
    all_goals
      refine ⟨tau v i j,(mem_phiMinus_free_closed hf ha _).2 ⟨i,(freeIn_iff_freeRise v i j).2 h,rfl⟩,?_⟩
      apply ((arc_data hv hjk hk hvj h).2.2 p q hp).2
      omega

theorem tf_arc_closed {n N j k r t : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hF : FreeLaw N)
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
        (fun hm => ((staircase_closed hA hF hjk hp hq).1 hm).elim h1 h2)⟩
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
      exact ⟨(mem_phiMinus_free_closed hF hA (tau v a j)).2 ⟨a, (freeIn_iff_freeRise v a j).2 ha, rfl⟩,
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
  rcases (staircase_closed hA hF hjk hp hq).1 hR with h | h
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
    obtain ⟨i, hi, hgi⟩ := (mem_phiMinus_free_closed hF hA g).1 hgG
    have hi' := (freeIn_iff_freeRise v i j).1 hi
    have ad := arc_data hv hjk hkN hvj hi'
    rw [hgi] at ad
    have c1 := (ad.2.2 q p hq).1 hgne
    exact (ad.2.2 p q hp).2 (by rcases c1 with ⟨a,b,c,d⟩|⟨a,b,c,d⟩; exact Or.inr ⟨c,d,a,b⟩; exact Or.inl ⟨c,d,a,b⟩)

theorem threshold_all_closed {n N j k p t : ℕ} {v : Inv}
    (hA : ClosedMark n N v j k) (hF : FreeLaw N)
    (hp : p = j ∨ p = k) (ht : t < ev v p) :
    ThresholdFace N v (phiMinus N v j) p t := by
  rcases hA.2.2.2.2.1.eq_or_lt with e | h
  · subst k
    have : p = j := hp.elim id id
    subst p
    rw [hA.2.2.2.2.2.2] at ht
    exact tf_fixed_closed hA hF ht
  · exact tf_arc_closed hA hF h hp

theorem adj_minus_all_closed {n N d j k : ℕ} {v : Inv} (hA : ClosedMark n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) (hW : ClosedMark n N (theta N d v) (sv d j) (sv d k)) (hvd : ev v (d+1) < ev v d) : StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  obtain ⟨D, hne⟩ := move_of_closed hA hd hn hm he hW hvd
  apply adjBeta_of_profiles_closed hA hd hn hm he hF hW hvd
  · intro p q hp hq
    rw [window_set_closed hW hF hp hq, surv_region_closed hA hd hn hm he hF hp hq, strip_all D hne hp hq]
    exact move_region D p q
  · have hasc : ev (theta N d v) d < ev (theta N d v) (d+1) :=
      (theta_flip_desc hA.2.1 hd hn).1 hvd
    apply box_rows_closed hW hF hd hn
    · unfold sv
      split_ifs <;> omega
    · unfold sv
      split_ifs <;> omega
    · exact hasc
  · exact gap_all_closed hA hd hn hm he hF hvd
  · have hp : d = j ∨ d = k := by omega
    exact threshold_all_closed hA hF hp (by omega)

#print axioms adj_minus_all_closed
end IG
