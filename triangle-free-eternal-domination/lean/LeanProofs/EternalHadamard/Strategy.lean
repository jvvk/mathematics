import LeanProofs.EternalHadamard.Code

/-!
# The guards' strategy

A position is a pair `(M, Y)`: `M` is the set of words *without* a guard, `Y` the set of edge ends with a guard.
`Good` is the invariant; `Good.word` and `Good.edge` answer the two kinds of attack.
-/

set_option linter.unusedSectionVars false

namespace EternalHadamard
open Finset

variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

/-- At every edge without two guards, both digits are common enough among unguarded and among guarded words. -/
def Clean (β : ω → ι → Bool) (M : Finset ω) (Y : Finset (ι × Bool)) : Prop :=
  ∀ i ∉ dbl Y, ∀ c, 2 ≤ cnt β M i c ∧ 1 ≤ cnt β Mᶜ i c ∧ (i ∈ emp Y → 2 ≤ cnt β Mᶜ i c)

/-- The invariant: unguarded words are matched into the guards, every unguarded edge end sees a guarded word, and
there are at most `t/2 - 6` double edges, or `t/2 - 5` when the position is clean. -/
structure Good (β : ω → ι → Bool) (t : ℕ) (M : Finset ω) (Y : Finset (ι × Bool)) : Prop where
  card : #M = #Y
  matched : Matched β M Y
  seen : ∀ i c, (i, c) ∉ Y → 1 ≤ cnt β Mᶜ i c
  few : 2 * #(dbl Y) + 12 ≤ t ∨ 2 * #(dbl Y) + 10 ≤ t ∧ Clean β M Y

variable {β : ω → ι → Bool} {t : ℕ} {M : Finset ω} {Y : Finset (ι × Bool)}

lemma dbl_mono {Y Z : Finset (ι × Bool)} (h : Y ⊆ Z) : dbl Y ⊆ dbl Z := by
  intro i hi; rw [mem_dbl true] at *; exact ⟨h hi.1, h hi.2⟩

/-- **Attack on an unguarded word.** -/
theorem Good.word (H : Code β t) (ht : 28 ≤ t) (G : Good β t M Y) {w : ω} (hw : w ∈ M) :
    ∃ y ∈ Y, β w y.1 = y.2 ∧ Good β t (M.erase w) (Y.erase y) := by
  obtain ⟨φ, h1, h2⟩ := G.matched
  have hM := G.card
  -- all requirements except `few` are automatic
  have key : ∀ y ∈ Y, β w y.1 = y.2 → Matched β (M.erase w) (Y.erase y) →
      2 * #(dbl (Y.erase y)) + 12 ≤ t → Good β t (M.erase w) (Y.erase y) := by
    intro y hy hwy hm hd
    refine ⟨by rw [card_erase_of_mem hw, card_erase_of_mem hy, hM], hm, ?_, Or.inl hd⟩
    intro i c hic
    by_cases h : (i, c) = y
    · subst h; exact one_le_cnt.2 ⟨w, by simp, hwy⟩
    · have : (i, c) ∉ Y := fun h' => hic (mem_erase.2 ⟨h, h'⟩)
      exact (G.seen i c this).trans (cnt_mono (compl_subset_compl.2 (erase_subset _ _)) i c)
  -- the word's own partner
  have own : Matched β (M.erase w) (Y.erase (φ w)) := by
    refine ⟨φ, fun v hv => ?_, h2.mono (by simp)⟩
    obtain ⟨hvw, hv⟩ := mem_erase.1 hv
    exact ⟨mem_erase.2 ⟨fun h => hvw (h2 hv hw h), (h1 v hv).1⟩, (h1 v hv).2⟩
  have hdrop : ∀ y ∈ Y, y.1 ∈ dbl Y → #(dbl (Y.erase y)) + 1 ≤ #(dbl Y) := by
    intro y hy hyd
    refine card_lt_card ⟨dbl_mono (erase_subset _ _), fun h => ?_⟩
    have := ((mem_dbl y.2).1 (h hyd)).1
    simp at this
  by_cases hlow : 2 * #(dbl Y) + 12 ≤ t
  · refine ⟨φ w, (h1 w hw).1, (h1 w hw).2, key _ (h1 w hw).1 (h1 w hw).2 own ?_⟩
    have := card_le_card (dbl_mono (erase_subset (φ w) Y)); omega
  · obtain ⟨hd, hcl⟩ := G.few.resolve_left hlow
    by_cases hiso : ∃ y ∈ Y, ∀ v ∈ M.erase w, β v y.1 ≠ y.2
    · obtain ⟨y, hy, hv⟩ := hiso
      obtain ⟨v, hvM, hφ⟩ := Matched.exists_partner hM h1 h2 hy
      have hvw : v = w := by
        by_contra hne
        exact hv v (mem_erase.2 ⟨hne, hvM⟩) (hφ ▸ (h1 v hvM).2)
      subst hvw
      have hyd : y.1 ∈ dbl Y := by
        by_contra hnd
        have h3 := (hcl y.1 hnd y.2).1
        have h4 := cnt_erase (β := β) M v y.1 y.2
        obtain ⟨u, hu, hu'⟩ := one_le_cnt.1 (by omega : 1 ≤ cnt β (M.erase v) y.1 y.2)
        exact hv u hu hu'
      have := hdrop y hy hyd
      refine ⟨y, hy, hφ ▸ (h1 v hvM).2, key y hy (hφ ▸ (h1 v hvM).2) (hφ ▸ own) (by omega)⟩
    · push Not at hiso
      obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(dbl Y))
      have hy : (j, β w j) ∈ Y := ((mem_dbl (β w j)).1 hj).1
      have hd1 := hdrop _ hy hj
      have hd2 : #(dbl Y) ≤ #(dbl (Y.erase (j, β w j))) + 1 := by
        have : (dbl Y).erase j ⊆ dbl (Y.erase (j, β w j)) := by
          intro i hi
          obtain ⟨hij, hi⟩ := mem_erase.1 hi
          rw [mem_dbl true] at *
          simp [hij, hi.1, by simpa using hi.2]
        have := card_le_card this
        have := card_erase_of_mem hj; omega
      have e1 := card_guards Y
      have e2 := card_dbl_add_emp Y
      rw [H.card_ι] at e1 e2
      have e3 := card_erase_of_mem hw
      have e4 := card_erase_of_mem hy
      refine ⟨_, hy, rfl, key _ hy rfl (H.matched ht (by omega) (by omega)
        (card_pos.1 (by omega)) fun y hyY => ?_) (by omega)⟩
      exact hiso y (mem_of_mem_erase hyY)

lemma cnt_compl_insert (M : Finset ω) (u : ω) (i : ι) (c : Bool) :
    cnt β Mᶜ i c ≤ cnt β (insert u M)ᶜ i c + 1 := by
  rw [compl_insert]; exact cnt_erase _ _ _ _

lemma cnt_compl_insert_of_ne {u : ω} {i : ι} {c : Bool} (h : β u i ≠ c) :
    cnt β (insert u M)ᶜ i c = cnt β Mᶜ i c := by
  rw [compl_insert]; exact cnt_erase_of_ne h

/-- Moving a guard from a word to an edge end keeps the matching. -/
lemma Matched.insert (h : Matched β M Y) {u : ω} (hu : u ∉ M) {y : ι × Bool} (hy : y ∉ Y)
    (huy : β u y.1 = y.2) : Matched β (insert u M) (insert y Y) := by
  obtain ⟨φ, h1, h2⟩ := h
  have hne : ∀ v ∈ M, v ≠ u := fun v hv h => hu (h ▸ hv)
  refine ⟨Function.update φ u y, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · simp [huy]
    · rw [Function.update_of_ne (hne v hv)]
      exact ⟨mem_insert_of_mem (h1 v hv).1, (h1 v hv).2⟩
  · intro v hv v' hv' h
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hv hv'
    rcases hv with rfl | hv <;> rcases hv' with rfl | hv'
    · rfl
    · rw [Function.update_self, Function.update_of_ne (hne v' hv')] at h
      exact absurd (h ▸ (h1 v' hv').1) hy
    · rw [Function.update_self, Function.update_of_ne (hne v hv)] at h
      exact absurd (h ▸ (h1 v hv).1) hy
    · rw [Function.update_of_ne (hne v hv), Function.update_of_ne (hne v' hv')] at h
      exact h2 hv hv' h

/-- With many guarded words, some guarded word with digit `b` at `i` is not the last one seen by any other
unguarded edge end. -/
lemma Code.choose (H : Code β t) {A : Finset ω} (hA : t + 4 < 2 * #A) (hA2 : 2 < #A)
    {U : ι → Bool → Prop} (hU : ∀ j c, U j c → 1 ≤ cnt β A j c) {i : ι} {b : Bool} (hi : U i b) :
    ∃ u ∈ A, β u i = b ∧ ∀ j c, U j c → (j, c) ≠ (i, b) → 1 ≤ cnt β (A.erase u) j c := by
  obtain ⟨u, hu, hub⟩ := one_le_cnt.1 (hU i b hi)
  by_contra hcon
  push Not at hcon
  -- each candidate `v` is the only word of `A` with some digit at some other coordinate
  have crit : ∀ v ∈ A, β v i = b → ∃ j c, j ≠ i ∧ cnt β A j c ≤ 1 ∧ β v j = c := by
    intro v hv hvb
    obtain ⟨j, c, hjc, hne, hlt⟩ := hcon v hv hvb
    have h1 := hU j c hjc
    have h2 := cnt_erase (β := β) A v j c
    have h3 : β v j = c := by
      by_contra h
      rw [cnt_erase_of_ne h] at hlt; omega
    refine ⟨j, c, ?_, by omega, h3⟩
    rintro rfl
    exact hne (by rw [← h3, hvb])
  obtain ⟨j, c, hji, hj1, hjc⟩ := crit u hu hub
  have hib : 2 ≤ cnt β A i b := by
    by_contra h
    have := H.near hji hj1 (by omega : cnt β A i b ≤ 1); omega
  have : 1 ≤ cnt β (A.erase u) i b := by
    have := cnt_erase (β := β) A u i b; omega
  obtain ⟨v, hv, hvb⟩ := one_le_cnt.1 this
  obtain ⟨hvu, hv⟩ := mem_erase.1 hv
  obtain ⟨j', c', -, hj1', hjc'⟩ := crit v hv hvb
  by_cases hjj : j = j'
  · subst hjj
    by_cases hcc : c = c'
    · subst hcc
      exact hvu (card_le_one.1 hj1 v (by simp [hv, hjc']) u (by simp [hu, hjc]))
    · have h1 := cnt_add (β := β) A j c
      have : c' = !c := by cases c <;> cases c' <;> simp_all
      rw [← this] at h1; omega
  · have := H.near hjj hj1 hj1'; omega

/-- **Attack on an unguarded edge end.** -/
theorem Good.edge (H : Code β t) (ht : 28 ≤ t) (G : Good β t M Y) {i : ι} {b : Bool} (hib : (i, b) ∉ Y) :
    (∃ u ∉ M, β u i = b ∧ Good β t (insert u M) (insert (i, b) Y)) ∨
    ((i, !b) ∈ Y ∧ Good β t M (insert (i, b) (Y.erase (i, !b)))) := by
  have e1 := card_guards Y
  have e2 := card_dbl_add_emp Y
  rw [H.card_ι] at e1 e2
  have hMc : #M + #Mᶜ + 1 = 2 * t := by rw [card_add_card_compl]; exact H.card_ω
  have hM := G.card
  have hbb : (i, b) ≠ (i, !b) := by simp
  have hbring : ∀ u ∉ M, β u i = b → (∀ j c, (j, c) ∉ Y → (j, c) ≠ (i, b) → 1 ≤ cnt β (insert u M)ᶜ j c) →
      (2 * #(dbl (insert (i, b) Y)) + 12 ≤ t ∨
        2 * #(dbl (insert (i, b) Y)) + 10 ≤ t ∧ Clean β (insert u M) (insert (i, b) Y)) →
      Good β t (insert u M) (insert (i, b) Y) := by
    intro u hu hub hs hf
    refine ⟨by rw [card_insert_of_notMem hu, card_insert_of_notMem hib, hM],
      G.matched.insert hu hib hub, fun j c hjc => ?_, hf⟩
    rw [mem_insert, not_or] at hjc
    exact hs j c hjc.2 hjc.1
  have hdble : i ∈ emp Y → dbl (insert (i, b) Y) = dbl Y := by
    intro hi
    have h2 := ((mem_emp b).1 hi).2
    ext j
    by_cases hji : j = i
    · subst hji
      rw [mem_dbl b, mem_dbl b]
      simp [h2, hib]
    · rw [mem_dbl true, mem_dbl true]; simp [hji]
  have hdbls : (i, !b) ∈ Y → dbl (insert (i, b) Y) = insert i (dbl Y) := by
    intro hi
    ext j
    by_cases hji : j = i
    · subst hji
      rw [mem_dbl b]
      simp [hi]
    · rw [mem_insert, mem_dbl true, mem_dbl true]; simp [hji]
  have hnd : i ∉ dbl Y := fun h => hib ((mem_dbl b).1 h).1
  by_cases hs : (i, !b) ∈ Y
  · -- one guard at the attacked edge
    have hne : i ∉ emp Y := fun h => ((mem_emp b).1 h).2 hs
    have e3 := card_dbl_add_emp_lt hnd hne
    rw [H.card_ι] at e3
    have hdc : #(dbl (insert (i, b) Y)) = #(dbl Y) + 1 := by
      rw [hdbls hs, card_insert_of_notMem hnd]
    by_cases hmany : 2 * #(dbl Y) + 14 ≤ t
    · left
      obtain ⟨u, hu, hub, h⟩ := H.choose (A := Mᶜ) (by omega) (by omega)
        (U := fun j c => (j, c) ∉ Y) G.seen hib
      refine ⟨u, by simpa using hu, hub, hbring u (by simpa using hu) hub ?_ (Or.inl (by omega))⟩
      intro j c h1 h2
      rw [compl_insert]; exact h j c h1 h2
    · by_cases hflip : 1 ≤ cnt β M i b ∧ 1 ≤ cnt β Mᶜ i (!b)
      · -- slide the guard along the edge
        right
        have hdf : dbl (insert (i, b) (Y.erase (i, !b))) = dbl Y := by
          ext j
          by_cases hji : j = i
          · subst hji
            rw [mem_dbl b, mem_dbl b]; simp [hib]
          · rw [mem_dbl true, mem_dbl true]; simp [hji]
        have hef : emp (insert (i, b) (Y.erase (i, !b))) = emp Y := by
          ext j
          by_cases hji : j = i
          · subst hji
            rw [mem_emp b, mem_emp b]; simp [hs]
          · rw [mem_emp true, mem_emp true]; simp [hji]
        have hcf : #M = #(insert (i, b) (Y.erase (i, !b))) := by
          rw [card_insert_of_notMem (fun h => hib (mem_of_mem_erase h)), card_erase_of_mem hs, hM]
          have := card_pos.2 ⟨_, hs⟩; omega
        refine ⟨hs, hcf, H.matched ht hcf (by omega) (by rw [hdf]; exact card_pos.1 (by omega)) ?_, ?_, ?_⟩
        · intro y hy
          rcases mem_insert.1 hy with rfl | hy
          · exact one_le_cnt.1 hflip.1
          · obtain ⟨φ, h1, h2⟩ := G.matched
            obtain ⟨w, hw, rfl⟩ := Matched.exists_partner hM h1 h2 (mem_of_mem_erase hy)
            exact ⟨w, hw, (h1 w hw).2⟩
        · intro j c hjc
          rw [mem_insert, not_or, mem_erase, not_and] at hjc
          by_cases h : (j, c) = (i, !b)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hflip.2
          · exact G.seen j c (hjc.2 h)
        · rw [hdf]
          refine G.few.imp_right fun h => ⟨h.1, fun j hj c => ?_⟩
          rw [hdf] at hj; rw [hef]; exact h.2 j hj c
      · -- the attacked edge becomes double and the position clean
        left
        have hlow : 2 * #(dbl Y) + 12 ≤ t := by
          refine G.few.resolve_right fun h => hflip ⟨?_, (h.2 i hnd (!b)).2.1⟩
          have := (h.2 i hnd b).1; omega
        obtain ⟨u, hu, hub⟩ := one_le_cnt.1 (G.seen i b hib)
        have hu' : u ∉ M := by simpa using hu
        have big : ∀ j, j ≠ i → ∀ c, 2 ≤ cnt β M j c ∧ 3 ≤ cnt β Mᶜ j c := by
          intro j hji c
          rcases Nat.lt_or_ge (cnt β M i b) 1 with h0 | h0
          · -- `M` is constant on the attacked edge
            constructor
            · by_contra h
              have := H.near hji (by omega : cnt β M j c ≤ 1) (by omega : cnt β M i b ≤ 0)
              omega
            · by_contra h
              have h3 := H.le_cnt_univ j c
              have h4 : cnt β {w ∈ (univ : Finset ω) | β w j = c} j (!c) ≤ 0 := by
                rw [cnt, filter_filter]; simp
              have h5 : cnt β {w ∈ (univ : Finset ω) | β w j = c} i b ≤ 2 := by
                have : ({w ∈ ({w ∈ (univ : Finset ω) | β w j = c} : Finset ω) | β w i = b} : Finset ω) ⊆
                    {w ∈ Mᶜ | β w j = c} := by
                  intro w hw
                  simp only [mem_filter, mem_univ, true_and, mem_compl] at hw ⊢
                  refine ⟨fun hwM => ?_, hw.1⟩
                  have := one_le_cnt.2 ⟨w, hwM, hw.2⟩; omega
                have := card_le_card this
                rw [cnt] at h ⊢; omega
              have := H.near hji h4 h5
              rw [cnt] at h3; omega
          · have h0' : cnt β Mᶜ i (!b) ≤ 0 := by
              by_contra h; exact hflip ⟨h0, by omega⟩
            constructor
            · by_contra h
              have h3 := H.le_cnt_univ i (!b)
              have h4 : cnt β {w ∈ (univ : Finset ω) | β w i = !b} i b ≤ 0 := by
                rw [cnt, filter_filter]; simp
                intro x h1 h2; rw [h2] at h1; simp at h1
              have h5 : cnt β {w ∈ (univ : Finset ω) | β w i = !b} j c ≤ 1 := by
                have : ({w ∈ ({w ∈ (univ : Finset ω) | β w i = !b} : Finset ω) | β w j = c} : Finset ω) ⊆
                    {w ∈ M | β w j = c} := by
                  intro w hw
                  simp only [mem_filter, mem_univ, true_and] at hw ⊢
                  refine ⟨?_, hw.2⟩
                  by_contra hwM
                  have := one_le_cnt.2 ⟨w, mem_compl.2 hwM, hw.1⟩; omega
                have := card_le_card this
                rw [cnt] at h ⊢; omega
              have := H.near hji h5 h4
              rw [cnt] at h3; omega
            · by_contra h
              have := H.near hji (by omega : cnt β Mᶜ j c ≤ 2) h0'
              omega
        have hcl : Clean β (insert u M) (insert (i, b) Y) := by
          intro j hj c
          have hji : j ≠ i := by
            rintro rfl; apply hj; rw [hdbls hs]; simp
          obtain ⟨h1, h2⟩ := big j hji c
          have h3 := cnt_mono (β := β) (subset_insert u M) j c
          have h4 := cnt_compl_insert (β := β) M u j c
          exact ⟨by omega, by omega, fun _ => by omega⟩
        refine ⟨u, hu', hub, hbring u hu' hub ?_ (Or.inr ⟨by omega, hcl⟩)⟩
        intro j c h1 h2
        by_cases hji : j = i
        · subst hji
          have hc : c = !b := by cases b <;> cases c <;> simp_all
          subst hc; exact absurd hs h1
        · have := (big j hji c).2
          have := cnt_compl_insert (β := β) M u j c; omega
  · -- no guard at the attacked edge
    left
    have hie : i ∈ emp Y := (mem_emp b).2 ⟨hib, hs⟩
    have he : 1 ≤ #(emp Y) := card_pos.2 ⟨i, hie⟩
    by_cases hlow : 2 * #(dbl Y) + 12 ≤ t
    · obtain ⟨u, hu, hub, h⟩ := H.choose (A := Mᶜ) (by omega) (by omega)
        (U := fun j c => (j, c) ∉ Y) G.seen hib
      refine ⟨u, by simpa using hu, hub, hbring u (by simpa using hu) hub ?_
        (Or.inl (by rw [hdble hie]; exact hlow))⟩
      intro j c h1 h2
      rw [compl_insert]; exact h j c h1 h2
    · obtain ⟨hd, hcl⟩ := G.few.resolve_left hlow
      -- avoid the at most two words that are rare elsewhere
      obtain ⟨u, hu, hub, h⟩ : ∃ u ∈ Mᶜ, β u i = b ∧ ∀ j, j ≠ i → ∀ c,
          cnt β Mᶜ j c ≤ 2 → β u j ≠ c := by
        by_cases hr : ∃ j, j ≠ i ∧ ∃ c, cnt β Mᶜ j c ≤ 2
        · obtain ⟨j, hji, c, hjc⟩ := hr
          have h3 : 3 ≤ cnt β Mᶜ i b := by
            by_contra h
            have := H.near hji hjc (by omega : cnt β Mᶜ i b ≤ 2); omega
          obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_card_lt_card
            (show #{w ∈ Mᶜ | β w j = c} < #{w ∈ Mᶜ | β w i = b} by rw [cnt] at hjc h3; omega)
          obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
          refine ⟨u, hu1, hu2, fun j' hj' c' h' => ?_⟩
          by_cases hjj : j' = j
          · subst hjj
            by_cases hcc : c' = c
            · subst hcc; exact fun h => hu' (mem_filter.2 ⟨hu1, h⟩)
            · have h1 := cnt_add (β := β) Mᶜ j' c
              have : c' = !c := by cases c <;> cases c' <;> simp_all
              rw [← this] at h1; omega
          · have := H.near hjj h' hjc; omega
        · push Not at hr
          obtain ⟨u, hu, hub⟩ := one_le_cnt.1 (G.seen i b hib)
          exact ⟨u, hu, hub, fun j hj c h => absurd h (by have := hr j hj c; omega)⟩
      have hcl' : Clean β (insert u M) (insert (i, b) Y) := by
        intro j hj c
        rw [hdble hie] at hj
        obtain ⟨h1, h2, h3⟩ := hcl j hj c
        have h4 := cnt_mono (β := β) (subset_insert u M) j c
        have h5 := cnt_compl_insert (β := β) M u j c
        by_cases hji : j = i
        · subst hji
          have := h3 hie
          refine ⟨by omega, by omega, fun h => ?_⟩
          exact absurd (mem_insert_self _ _) ((mem_emp b).1 h).1
        · by_cases h6 : cnt β Mᶜ j c ≤ 2
          · rw [cnt_compl_insert_of_ne (h j hji c h6)]
            refine ⟨by omega, h2, fun h => h3 ?_⟩
            rw [mem_emp true] at h ⊢
            exact ⟨fun h' => h.1 (mem_insert_of_mem h'), fun h' => h.2 (mem_insert_of_mem h')⟩
          · exact ⟨by omega, by omega, fun _ => by omega⟩
      refine ⟨u, by simpa using hu, hub, hbring u (by simpa using hu) hub ?_
        (Or.inr ⟨by rw [hdble hie]; exact hd, hcl'⟩)⟩
      intro j c h1 h2
      refine (hcl' j ?_ c).2.1
      rw [hdble hie]
      exact fun h => h1 (by have := (mem_dbl c).1 h; exact this.1)

/-- The starting position: every word guarded, no guard on an edge. -/
lemma Good.start (H : Code β t) (ht : 28 ≤ t) : Good β t ∅ ∅ := by
  refine ⟨rfl, ⟨fun _ => ⟨(Fintype.card_pos_iff.1 (by rw [H.card_ι]; omega)).some, true⟩, by simp, by simp⟩, ?_, ?_⟩
  · intro i c _
    have := H.le_cnt_univ i c
    rw [compl_empty]; omega
  · left
    have : dbl (∅ : Finset (ι × Bool)) = ∅ := by ext; simp [dbl]
    rw [this]; simp; omega

end EternalHadamard
