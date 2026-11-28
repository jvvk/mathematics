import LeanProofs.Slit236.Canonical

/-!
# Stanley's Problems 236–237: canonical readings in terms of pieces

The atoms of a balanced word at height `0` are exactly the first atoms of its pieces (`zero_iff`). So a balanced word
with distinct labels is a canonical reading iff its list of pieces is a cycle for the first-label key
(`canon_iff_isCyc`), which turns Lemma 3(i) of `Pieces.lean` into the note's statement about cycles.
-/

namespace Slit236

variable {γ : Type*} {f : γ → ℤ} (lab : γ → ℕ)

/-- Starting positions of the pieces. -/
def starts (ps : List (List γ)) : List ℕ := (List.range ps.length).map fun j => ((ps.take j).map List.length).sum

lemma zero_iff : ∀ (ps : List (List γ)), (∀ p ∈ ps, Prim f p) → ∀ i, i < ps.flatten.length →
    (inc f (ps.flatten.take i) = 0 ↔ ∃ j < ps.length, i = ((ps.take j).map List.length).sum)
  | [], _, i, hi => by simp at hi
  | p :: ps, h, i, hi => by
    have hp := h p (by simp)
    rw [List.flatten_cons, List.take_append, inc_append]
    by_cases hip : i < p.length
    · rw [show i - p.length = 0 by omega, List.take_zero, inc_nil, add_zero]
      constructor
      · intro e
        refine ⟨0, by simp, ?_⟩
        by_contra hne
        have := hp.2.2 i (by simp at hne ⊢; omega) hip
        rw [e] at this; exact lt_irrefl _ this
      · rintro ⟨j, hj, e⟩
        rcases j with _ | j
        · simp at e; subst e; simp [inc]
        · exfalso; simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at e; omega
    · rw [List.take_of_length_le (by omega), hp.2.1, zero_add]
      have hi' : i - p.length < ps.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hi; omega
      rw [zero_iff ps (fun q hq => h q (by simp [hq])) (i - p.length) hi']
      constructor
      · rintro ⟨j, hj, e⟩
        exact ⟨j + 1, by simp; omega, by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩
      · rintro ⟨j, hj, e⟩
        rcases j with _ | j
        · simp at e; have := List.length_pos_of_ne_nil hp.1; omega
        · simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at e
          exact ⟨j, by simp at hj; omega, by omega⟩

lemma lab_start : ∀ (ps : List (List γ)), (∀ p ∈ ps, p ≠ []) → ∀ j (hj : j < ps.length)
    (hi : ((ps.take j).map List.length).sum < ps.flatten.length),
    lab (ps.flatten[((ps.take j).map List.length).sum]) = plab lab ps[j]
  | [], _, j, hj, _ => by simp at hj
  | p :: ps, h, j, hj, hi => by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h p (by simp))
    rcases j with _ | j
    · simp [plab]
    · have hi' : ((ps.take j).map List.length).sum < ps.flatten.length := by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
          List.length_cons] at hi; omega
      have := lab_start ps (fun q hq => h q (by simp [hq])) j (by simp at hj; omega) hi'
      simp only [List.getElem_cons_succ]
      rw [← this]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.length_cons]
      rw [List.getElem_append_right (by simp)]
      congr 2
      simp

lemma length_flatten_take_lt {ps : List (List γ)} (h : ∀ p ∈ ps, p ≠ []) {j : ℕ} (hj : j < ps.length) :
    ((ps.take j).map List.length).sum < ps.flatten.length := by
  have e : ps.flatten.length = ((ps.take j).map List.length).sum + ((ps.drop j).map List.length).sum := by
    rw [List.length_flatten, ← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [e]
  have : 0 < ((ps.drop j).map List.length).sum := by
    obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil (show ps.drop j ≠ [] by simp; omega)
    rw [hq, List.map_cons, List.sum_cons]
    have : q ≠ [] := h q (List.mem_of_mem_drop (show q ∈ ps.drop j by rw [hq]; simp))
    have := List.length_pos_of_ne_nil this
    omega
  omega

lemma canon_flatten_iff (pc : List (List γ)) (hprim : ∀ p ∈ pc, Prim f p) (hnd : (pc.flatten.map lab).Nodup) :
    Canon lab f pc.flatten ↔ IsCyc (plab lab) pc := by
  have hne : ∀ p ∈ pc, p ≠ [] := fun p hp => (hprim p hp).1
  have hb : Bal f pc.flatten := bal_flatten pc fun p hp => prim_bal (hprim p hp)
  have hpnd : (pc.map (plab lab)).Nodup := (plab_sublist lab pc hne).nodup hnd
  constructor
  · rintro ⟨h0, -, hlab⟩
    cases pc with
    | nil => simp at h0
    | cons hd tl =>
      refine ⟨hd, tl, rfl, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hj' : j + 1 < (hd :: tl).length := by simp; omega
      have hi := length_flatten_take_lt hne hj'
      have hzero := (zero_iff (hd :: tl) hprim _ hi).2 ⟨j + 1, hj', rfl⟩
      have h0' := lab_start lab (hd :: tl) hne 0 (by simp) (by simpa using h0)
      have hj1 := lab_start lab (hd :: tl) hne (j + 1) hj' hi
      have key := hlab _ hi hzero
      simp only [List.get_eq_getElem] at key
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.getElem_cons_zero] at h0'
      rw [h0', hj1] at key
      simp only [List.getElem_cons_succ] at key
      rcases key.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        simp only [List.map_cons, List.nodup_cons] at hpnd
        exact hpnd.1 (List.mem_map.2 ⟨tl[j], List.getElem_mem _, heq.symm⟩)
  · rintro ⟨hd, tl, rfl, hcyc⟩
    have hlen : 0 < (hd :: tl).flatten.length := by
      rw [List.flatten_cons, List.length_append]
      have := List.length_pos_of_ne_nil (hne hd (by simp)); omega
    refine ⟨hlen, hb, fun i hi hz => ?_⟩
    simp only [List.get_eq_getElem]
    obtain ⟨j, hj, rfl⟩ := (zero_iff (hd :: tl) hprim i hi).1 hz
    have e0 := lab_start lab (hd :: tl) hne 0 (by simp) (by simpa using hlen)
    simp only [List.take_zero, List.map_nil, List.sum_nil, List.getElem_cons_zero] at e0
    rw [e0, lab_start lab (hd :: tl) hne j hj hi]
    rcases j with _ | j
    · simp
    · simp only [List.getElem_cons_succ]
      exact (hcyc _ (List.getElem_mem _)).le

/-- **A balanced word with distinct labels is a canonical reading iff its pieces form a cycle.** -/
theorem canon_iff_isCyc {c : List γ} (hb : Bal f c) (hnd : (c.map lab).Nodup) :
    Canon lab f c ↔ IsCyc (plab lab) (pieces (f := f) c) := by
  obtain ⟨hprim, hflat⟩ := pieces_spec hb
  have := canon_flatten_iff lab (pieces (f := f) c) hprim (by rw [hflat]; exact hnd)
  rwa [hflat] at this

end Slit236
