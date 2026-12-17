import Core
import ColourBase
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E]

omit [Fintype E] in
private theorem ext_col {S : Finset V} {x} (hl : Low G p S x) (c : V → Bool) :
    ∃ d : V → Bool, (∀ v, v ≠ x → d v = c v) ∧
      ∀ y ∈ S, y ≠ x → link G p x y → d x ≠ d y := by
  by_cases h : ∃ y ∈ S.erase x, link G p x y
  · obtain ⟨y0, hy0, hl0⟩ := h
    refine ⟨fun v => if v = x then !c y0 else c v, ?_, ?_⟩
    · intro v hv
      simp [hv]
    · intro y hy hyx hk
      have heq := hl y0 (mem_of_mem_erase hy0) y hy hl0 hk
      rw [← heq] at hyx ⊢
      have : c y0 = true ∨ c y0 = false := by cases c y0 <;> simp
      rcases this with h | h <;> simp [hyx, h]
  · exact ⟨c, fun _ _ => rfl, fun y hy hyx hk =>
      absurd ⟨y, mem_erase.2 ⟨hyx, hy⟩, hk⟩ h⟩

theorem peel {S : Finset V} {x} (hl : Low G p S x) (_hx : x ∈ S) (c : V → Bool) :
    ∃ d, num (bad G p S d) ≤ num (bad G p (S.erase x) c) := by
  obtain ⟨d, hd, hd2⟩ := ext_col hl c
  refine ⟨d, num_mono ?_⟩
  intro e he
  obtain ⟨hB, ha, hb, hc⟩ := he
  by_cases h1 : G.a e = x
  · have h2 : G.b e ≠ x := fun h => G.loop e (h1.trans h.symm)
    have hk : link G p x (G.b e) := by
      have := be_link hB
      rw [h1] at this
      exact this
    rw [h1] at hc
    exact absurd hc (hd2 (G.b e) hb h2 hk)
  · by_cases h2 : G.b e = x
    · have hk : link G p x (G.a e) := by
        have := link_sym (be_link hB)
        rw [h2] at this
        exact this
      rw [h2] at hc
      exact absurd hc.symm (hd2 (G.a e) ha h1 hk)
    · exact ⟨hB, mem_erase.2 ⟨h1, ha⟩, mem_erase.2 ⟨h2, hb⟩,
        (hd _ h1).symm.trans (hc.trans (hd _ h2))⟩

private theorem proper_of_zero {S : Finset V} {c : V → Bool}
    (h : num (bad G p S c) = 0) : Proper G p S c := by
  intro x hx y hy hk hc
  obtain ⟨e, hB, hi, hj, hne⟩ := hk
  have h0 : ¬ 0 < num (bad G p S c) := by omega
  rw [num_pos] at h0
  apply h0
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨e, hB, by rw [← h1]; exact hx, by rw [← h2]; exact hy,
      by rw [← h1, ← h2]; exact hc⟩
  · exact ⟨e, hB, by rw [← h2]; exact hy, by rw [← h1]; exact hx,
      by rw [← h1, ← h2]; exact hc.symm⟩
  · exact absurd (h1.trans h2.symm) hne

private theorem zero_of_proper {S : Finset V} {c : V → Bool}
    (h : Proper G p S c) : num (bad G p S c) = 0 := by
  have h0 : ¬ 0 < num (bad G p S c) := by
    rw [num_pos]
    rintro ⟨e, hB, ha, hb, hc⟩
    exact h _ ha _ hb (be_link hB) hc
  omega

theorem forest {S : Finset V} (hf : ∀ T ⊆ S, ¬ RingSet G p T) : ∃ c, Proper G p S c := by
  revert hf
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hf
    by_cases hne : S.Nonempty
    · have hex : ∃ x ∈ S, Low G p S x := by
        by_contra hn
        exact hf S (subset_refl _) ⟨hne, fun x hx hl => hn ⟨x, hx, hl⟩⟩
      obtain ⟨x, hx, hl⟩ := hex
      obtain ⟨c, hc⟩ := ih (S.erase x) (erase_ssubset hx)
        (fun T hT => hf T (hT.trans (erase_subset _ _)))
      obtain ⟨d, hd⟩ := peel hl hx c
      have h0 := zero_of_proper hc
      exact ⟨d, proper_of_zero (by omega)⟩
    · refine ⟨fun _ => true, ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hne

theorem one_bad (hb : ∀ x, degB G p x ≤ 2) {S : Finset V}
    (hs : RingSet G p S) (hm : ∀ T, T ⊂ S → ¬ RingSet G p T) :
    ∃ c, num (bad G p S c) ≤ 1 := by
  obtain ⟨x, hx⟩ := hs.1
  obtain ⟨c, hp⟩ := forest (S := S.erase x)
    (fun T hT => hm T (hT.trans_ssubset (erase_ssubset hx)))
  obtain ⟨y, hy, z, hz, hk, _, _⟩ := get_two (hs.2 x hx)
  obtain ⟨e0, hB0, hxi, hyi, hxy⟩ := hk
  obtain ⟨d, hd⟩ : ∃ d : V → Bool, ∀ v, d v = if v = x then !c y else c v :=
    ⟨_, fun _ => rfl⟩
  have key : d x ≠ d y := by
    rw [hd x, hd y, ite_eq_left rfl, ite_eq_right hxy.symm]
    cases c y <;> simp
  have hsub : (univ.filter (bad G p S d)) ⊆ univ.filter (BI G p x) := by
    intro e he
    obtain ⟨_, hB, ha, hb', hc⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases hi : Inc G x e
    · exact ⟨hi, hB⟩
    · exfalso
      have h1 : G.a e ≠ x := fun h => hi (Or.inl h.symm)
      have h2 : G.b e ≠ x := fun h => hi (Or.inr h.symm)
      simp only [hd, h1, h2, ite_false] at hc
      exact hp (G.a e) (mem_erase.2 ⟨h1, ha⟩) (G.b e) (mem_erase.2 ⟨h2, hb'⟩)
        (be_link hB) hc
  have hss : (univ.filter (bad G p S d)) ⊂ univ.filter (BI G p x) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨e0, mem_filter.2 ⟨mem_univ _, ⟨hxi, hB0⟩⟩, ?_⟩
    intro h
    obtain ⟨_, _, _, _, hc⟩ := mem_filter.1 h
    rcases hxi with h1 | h1 <;> rcases hyi with h2 | h2
    · exact hxy (h1.trans h2.symm)
    · rw [← h1, ← h2] at hc
      exact key hc
    · rw [← h1, ← h2] at hc
      exact key hc.symm
    · exact hxy (h1.trans h2.symm)
  refine ⟨d, ?_⟩
  have h3 := card_lt_card hss
  have h2 := hb x
  unfold degB num at h2
  unfold num
  omega

end TC
