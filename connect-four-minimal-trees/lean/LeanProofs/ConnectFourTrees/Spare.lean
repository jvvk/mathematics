import LeanProofs.ConnectFourTrees.Game

/-!
# Transferring a Maker strategy to a larger game

`MB.lift`: a Maker win on targets `H1` is a Maker win on `H2` when every `H1` target, together
with cells `K` Maker already owns, contains an `H2` target. Maker may own extra cells that are
Breaker's in the first game, and Breaker may own fewer cells.

`MB.spare`: the same with two spare cells `s1, s2`, free in the second game and dead in the
first, when every `H1` target with either spare added contains an `H2` target. Maker plays the
first game; if Breaker takes a spare, Maker takes the other and continues with `MB.lift`; when
an `H1` target is complete, a free spare finishes. This is the spare-vertex argument of the
degree lemma.
-/

namespace ConnectFourTrees

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem MB.lift {H1 H2 : Finset (Finset V)} {K : Finset V}
    (hH : ∀ t ∈ H1, ∃ t' ∈ H2, t' ⊆ t ∪ K) {A Ba : Finset V} (h : MB H1 A Ba) :
    ∀ As Bs : Finset V, A ⊆ As → As ⊆ A ∪ Ba → K ⊆ As → Bs ⊆ Ba → MB H2 As Bs := by
  induction h with
  | won hc =>
      intro As Bs hA _ hK _
      obtain ⟨t, ht, htA⟩ := hc
      obtain ⟨t', ht', hs⟩ := hH t ht
      exact .won ⟨t', ht', hs.trans (union_subset (htA.trans hA) hK)⟩
  | @win1 A Ba x hxA hxB hc =>
      intro As Bs hA hAs hK hB
      obtain ⟨t, ht, htA⟩ := hc
      obtain ⟨t', ht', hs⟩ := hH t ht
      have hxAs : x ∉ As := fun h => by
        rcases mem_union.1 (hAs h) with h | h
        exacts [hxA h, hxB h]
      exact .win1 x hxAs (fun h => hxB (hB h)) ⟨t', ht', hs.trans (union_subset
        (htA.trans (insert_subset_insert _ hA)) (hK.trans (subset_insert _ _)))⟩
  | @move A Ba x hxA hxB hex _ ih =>
      intro As Bs hA hAs hK hB
      obtain ⟨y', hy'1, hy'2⟩ := hex
      have hnot : ∀ z, z ∉ A → z ∉ Ba → z ∉ As := fun z h1 h2 h => by
        rcases mem_union.1 (hAs h) with h | h
        exacts [h1 h, h2 h]
      have hy'As : y' ∉ insert x As := by
        simp only [mem_insert, not_or] at hy'1 ⊢
        exact ⟨hy'1.1, hnot y' hy'1.2 hy'2⟩
      refine .move x (hnot x hxA hxB) (fun h => hxB (hB h)) ⟨y', hy'As, fun h => hy'2 (hB h)⟩
        (fun y hy1 hy2 => ?_)
      have hA' : insert x A ⊆ insert x As := insert_subset_insert _ hA
      have hK' : K ⊆ insert x As := hK.trans (subset_insert _ _)
      have hAs' : ∀ w, insert x As ⊆ insert x A ∪ insert w Ba := fun w v hv => by
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_union_left _ (mem_insert_self _ _)
        rcases mem_union.1 (hAs hv) with h | h
        · exact mem_union_left _ (mem_insert_of_mem h)
        · exact mem_union_right _ (mem_insert_of_mem h)
      by_cases hyB : y ∈ Ba
      · exact ih y' hy'1 hy'2 _ _ hA' (hAs' y') hK'
          (insert_subset (mem_insert_of_mem hyB) (hB.trans (subset_insert _ _)))
      · exact ih y (fun h => hy1 (hA' h)) hyB _ _ hA' (hAs' y) hK' (insert_subset_insert _ hB)

omit [Fintype V] in
theorem MB.spare {H1 H2 : Finset (Finset V)} {K : Finset V} {s1 s2 : V} (hs : s1 ≠ s2)
    (hH : ∀ t ∈ H1, ∀ s, (s = s1 ∨ s = s2) → ∃ t' ∈ H2, t' ⊆ insert s (t ∪ K))
    {A Ba : Finset V} (h : MB H1 A Ba) :
    ∀ As Bs : Finset V, A ⊆ As → As ⊆ A ∪ Ba → K ⊆ As → Bs ⊆ Ba → s1 ∈ Ba → s2 ∈ Ba →
      s1 ∉ As → s2 ∉ As → s1 ∉ Bs → s2 ∉ Bs → MB H2 As Bs := by
  induction h with
  | won hc =>
      intro As Bs hA _ hK _ _ _ h1A _ h1B _
      obtain ⟨t, ht, htA⟩ := hc
      obtain ⟨t', ht', hsub⟩ := hH t ht s1 (.inl rfl)
      exact .win1 s1 h1A h1B ⟨t', ht', hsub.trans
        (insert_subset_insert _ (union_subset (htA.trans hA) hK))⟩
  | @win1 A Ba x hxA hxB hc =>
      intro As Bs hA hAs hK hB h1 h2 h1A h2A h1B h2B
      obtain ⟨t, ht, htA⟩ := hc
      have hxAs : x ∉ As := fun h => by
        rcases mem_union.1 (hAs h) with h | h
        exacts [hxA h, hxB h]
      have hx1 : s1 ≠ x := fun e => hxB (e ▸ h1)
      have hx2 : s2 ≠ x := fun e => hxB (e ▸ h2)
      refine .move x hxAs (fun h => hxB (hB h)) ⟨s1, by simp [hx1, h1A], h1B⟩
        (fun y _ _ => ?_)
      have key : ∀ s, (s = s1 ∨ s = s2) → s ≠ y → s ∉ As → s ≠ x → s ∉ Bs →
          MB H2 (insert x As) (insert y Bs) := fun s hs' hsy hsA hsx hsB => by
        obtain ⟨t', ht', hsub⟩ := hH t ht s hs'
        refine .win1 s (by simp [hsx, hsA]) (by simp [hsy, hsB]) ⟨t', ht', hsub.trans ?_⟩
        exact insert_subset_insert _ (union_subset (htA.trans (insert_subset_insert _ hA))
          (hK.trans (subset_insert _ _)))
      by_cases hy : s1 = y
      · exact key s2 (.inr rfl) (fun e => hs (hy.trans e.symm)) h2A hx2 h2B
      · exact key s1 (.inl rfl) hy h1A hx1 h1B
  | @move A Ba x hxA hxB hex hmv ih =>
      intro As Bs hA hAs hK hB h1 h2 h1A h2A h1B h2B
      obtain ⟨y', hy'1, hy'2⟩ := hex
      have hnot : ∀ z, z ∉ A → z ∉ Ba → z ∉ As := fun z h1 h2 h => by
        rcases mem_union.1 (hAs h) with h | h
        exacts [h1 h, h2 h]
      have hx1 : s1 ≠ x := fun e => hxB (e ▸ h1)
      have hx2 : s2 ≠ x := fun e => hxB (e ▸ h2)
      refine .move x (hnot x hxA hxB) (fun h => hxB (hB h)) ⟨s1, by simp [hx1, h1A], h1B⟩
        (fun y hy1 hy2 => ?_)
      have hA' : insert x A ⊆ insert x As := insert_subset_insert _ hA
      have hK' : K ⊆ insert x As := hK.trans (subset_insert _ _)
      have hAs' : ∀ w, insert x As ⊆ insert x A ∪ insert w Ba := fun w v hv => by
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_union_left _ (mem_insert_self _ _)
        rcases mem_union.1 (hAs hv) with h | h
        · exact mem_union_left _ (mem_insert_of_mem h)
        · exact mem_union_right _ (mem_insert_of_mem h)
      have hy'x : y' ∉ insert x As := by
        simp only [mem_insert, not_or] at hy'1 ⊢
        exact ⟨hy'1.1, hnot y' hy'1.2 hy'2⟩
      -- Breaker takes a spare: Maker takes the other and plays on with one spare in hand
      have other : ∀ sj, (sj = s1 ∨ sj = s2) → y ∈ Ba → sj ∈ Ba → sj ∉ As → sj ≠ x →
          sj ≠ y → sj ∉ Bs → MB H2 (insert x As) (insert y Bs) := by
        intro sj hsj hyBa hsjB hsjA hsjx hsjy hsjBs
        have hH' : ∀ t ∈ H1, ∃ t' ∈ H2, t' ⊆ t ∪ insert sj K := fun t ht => by
          obtain ⟨t', ht', hsub⟩ := hH t ht sj hsj
          refine ⟨t', ht', hsub.trans fun v hv => ?_⟩
          simp only [mem_insert, mem_union] at hv ⊢
          tauto
        have hy'sj : y' ≠ sj := fun e => hy'2 (e ▸ hsjB)
        refine .move sj (by simp [hsjx, hsjA]) (by simp [hsjy, hsjBs])
          ⟨y', by simp only [mem_insert, not_or] at hy'x ⊢; exact ⟨hy'sj, hy'x⟩,
            fun h => by
              rcases mem_insert.1 h with e | h
              · exact hy'2 (e ▸ hyBa)
              · exact hy'2 (hB h)⟩ (fun y2 hy21 hy22 => ?_)
        have hAs2 : ∀ w, insert sj (insert x As) ⊆ insert x A ∪ insert w Ba := fun w v hv => by
          rcases mem_insert.1 hv with rfl | hv
          · exact mem_union_right _ (mem_insert_of_mem hsjB)
          · exact hAs' w hv
        have hAsub : insert x A ⊆ insert sj (insert x As) := hA'.trans (subset_insert _ _)
        have hKsub : insert sj K ⊆ insert sj (insert x As) := insert_subset_insert _ hK'
        have hBsub : ∀ w, y2 ∈ insert w Ba → insert y2 (insert y Bs) ⊆ insert w Ba :=
          fun w hw => insert_subset hw (insert_subset (mem_insert_of_mem hyBa)
            (hB.trans (subset_insert _ _)))
        by_cases hy2B : y2 ∈ Ba
        · exact MB.lift hH' (hmv y' hy'1 hy'2) _ _ hAsub (hAs2 y') hKsub
            (hBsub y' (mem_insert_of_mem hy2B))
        · exact MB.lift hH' (hmv y2 (fun h => hy21 (hAsub h)) hy2B) _ _ hAsub (hAs2 y2) hKsub
            (hBsub y2 (mem_insert_self _ _))
      by_cases hy1' : y = s1
      · subst hy1'
        exact other s2 (.inr rfl) h1 h2 h2A hx2 (Ne.symm hs) h2B
      by_cases hy2' : y = s2
      · subst hy2'
        exact other s1 (.inl rfl) h2 h1 h1A hx1 hs h1B
      have hs1 : s1 ∉ insert x As := by simp [hx1, h1A]
      have hs2 : s2 ∉ insert x As := by simp [hx2, h2A]
      have hs1B : s1 ∉ insert y Bs := by simp [Ne.symm hy1', h1B]
      have hs2B : s2 ∉ insert y Bs := by simp [Ne.symm hy2', h2B]
      by_cases hyB : y ∈ Ba
      · exact ih y' hy'1 hy'2 _ _ hA' (hAs' y') hK'
          (insert_subset (mem_insert_of_mem hyB) (hB.trans (subset_insert _ _)))
          (mem_insert_of_mem h1) (mem_insert_of_mem h2) hs1 hs2 hs1B hs2B
      · exact ih y (fun h => hy1 (hA' h)) hyB _ _ hA' (hAs' y) hK' (insert_subset_insert _ hB)
          (mem_insert_of_mem h1) (mem_insert_of_mem h2) hs1 hs2 hs1B hs2B

end ConnectFourTrees
