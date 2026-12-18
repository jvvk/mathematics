import LeanProofs.WilfInvolution.Signature

/-!
# Wilf's identity, Section 4: the signed count equals the number of fixed points

`HistSet m L`: closed legal coloured histories of length `L` from the standard start (both colours on
`0, …, m-1`). With sign `(-1)^(red events)`, the involution cancels every non-fixed history in pairs and every
fixed history has sign `+1`, so the signed count is `#FixSet m L`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

/-- Closed legal coloured histories. -/
noncomputable def HistSet (m L : ℕ) : Finset (List Event) :=
  (listsOf (evSet (m + L + 1)) L).filter fun h => Legal (stdStart m) h ∧ states (stdStart m) h L = stdStart m

lemma swapAt_nosingle {st : State} (hs : ∀ z, ¬ single st.1 st.2 z) (f : ℕ → Bool) : swapAt f st = st := by
  ext z <;> simp only [swapAt] <;> have := hs z <;> unfold single at this <;> rw [not_not.1 this] <;> simp

lemma invol_length (start : State) (h : List Event) : (invol start h).length = h.length := by
  unfold invol; split_ifs
  · exact toggle_length _ _
  · exact recolourHist_length _ _ _
  · rfl

lemma invol_ret {start : State} {h : List Event} (hl : Legal start h) (hstart : ∀ z, ¬ single start.1 start.2 z)
    (hL : ∀ z, ¬ single (states start h h.length).1 (states start h h.length).2 z) :
    states start (invol start h) h.length = states start h h.length := by
  unfold invol
  split_ifs with hd ho
  · have htm := Finset.min'_mem _ hd
    simp only [doubleLoops, Finset.mem_filter, Finset.mem_range] at htm
    rw [getD_eq_get _ _ htm.1] at htm
    exact states_toggle _ _ _ htm.1 htm.2.1 _
  · rw [(recolour_hist hl _ (classK_closed start h _) hstart).2 _ le_rfl, swapAt_nosingle hL]
  · rfl

lemma hist_mem {m L : ℕ} {h : List Event} : h ∈ HistSet m L ↔
    h.length = L ∧ Legal (stdStart m) h ∧ states (stdStart m) h L = stdStart m := by
  simp only [HistSet, Finset.mem_filter, mem_listsOf]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun ev hev => ?_⟩, h2, h3⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hev
    rw [mem_evSet]; have := hist_bound h2 t ht; rwa [h1] at this

lemma invol_mem {m L : ℕ} {h : List Event} (hh : h ∈ HistSet m L) : invol (stdStart m) h ∈ HistSet m L := by
  obtain ⟨hlen, hl, hret⟩ := hist_mem.1 hh
  have hL : ∀ z, ¬ single (states (stdStart m) h h.length).1 (states (stdStart m) h h.length).2 z := by
    rw [hlen, hret]; exact stdStart_nosingle m
  refine hist_mem.2 ⟨by rw [invol_length, hlen], (invol_spec hl (stdStart_nosingle m)).1, ?_⟩
  rw [← hlen, invol_ret hl (stdStart_nosingle m) hL, hlen, hret]

lemma sign_parity {m L : ℕ} {h : List Event} (hh : h ∈ HistSet m L) : redEvents h % 2 = redLoops h % 2 := by
  obtain ⟨hlen, hl, hret⟩ := hist_mem.1 hh
  exact redEvents_parity hl (m := m) (fun z hz => by simp [stdStart]; omega)
    (by rw [hlen, hret])

/-- **The signed count of closed coloured histories is the number of fixed points.** -/
theorem signed_sum (m L : ℕ) :
    ∑ h ∈ HistSet m L, (-1 : ℤ) ^ redEvents h = ((FixSet m L).card : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (HistSet m L) (fun h => invol (stdStart m) h = h)]
  have hfix : (HistSet m L).filter (fun h => invol (stdStart m) h = h) = FixSet m L := by
    ext h; simp only [Finset.mem_filter, hist_mem, FixSet, mem_listsOf]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, fun ev hev => ?_⟩, h2, h3, h4⟩
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hev
      rw [mem_evSet]; have := hist_bound h2 t ht; rwa [h1] at this
    · rintro ⟨⟨h1, -⟩, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  have hone : ∀ h ∈ (HistSet m L).filter (fun h => invol (stdStart m) h = h), (-1 : ℤ) ^ redEvents h = 1 := by
    intro h hh
    obtain ⟨hh, hf⟩ := Finset.mem_filter.1 hh
    have hev := (invol_spec (hist_mem.1 hh).2.1 (stdStart_nosingle m)).2.2.2 hf
    have hp := sign_parity hh
    apply Even.neg_one_pow
    rw [Nat.even_iff]; rw [Nat.even_iff] at hev; omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, hfix, nsmul_eq_mul, mul_one]
  have hzero : ∑ h ∈ (HistSet m L).filter (fun h => ¬ invol (stdStart m) h = h), (-1 : ℤ) ^ redEvents h = 0 := by
    refine Finset.sum_involution (fun h _ => invol (stdStart m) h) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨hh, hne⟩ := Finset.mem_filter.1 hh
      have hl := (hist_mem.1 hh).2.1
      have hflip := (invol_spec hl (stdStart_nosingle m)).2.2.1 hne
      have p1 := sign_parity hh
      have p2 := sign_parity (invol_mem hh)
      rcases Nat.mod_two_eq_zero_or_one (redEvents h) with e1 | e1
      · have : redEvents (invol (stdStart m) h) % 2 = 1 := by omega
        rw [(Nat.even_iff.2 e1).neg_one_pow, (Nat.odd_iff.2 this).neg_one_pow]; norm_num
      · have : redEvents (invol (stdStart m) h) % 2 = 0 := by omega
        rw [(Nat.odd_iff.2 e1).neg_one_pow, (Nat.even_iff.2 this).neg_one_pow]; norm_num
    · intro h hh _; exact (Finset.mem_filter.1 hh).2
    · intro h hh
      obtain ⟨hh', hne⟩ := Finset.mem_filter.1 hh
      have hinv := (invol_spec (hist_mem.1 hh').2.1 (stdStart_nosingle m)).2.1
      refine Finset.mem_filter.2 ⟨invol_mem hh', fun he => hne ?_⟩
      rw [← hinv, he]; exact he
    · intro h hh
      exact (invol_spec (hist_mem.1 (Finset.mem_filter.1 hh).1).2.1 (stdStart_nosingle m)).2.1
  rw [hzero, add_zero]

/-- **Sections 4-6 together:** for `k = 2m`, the signed count of closed coloured histories of length `2n` is
`C(2n, n) · cnt 0 (UⁿDⁿ) 0`. -/
theorem signed_sum_eq (m n : ℕ) :
    ∑ h ∈ HistSet m (2 * n), (-1 : ℤ) ^ redEvents h =
      ((2 * n).choose n * cnt (0 : Fin (2 * m) → ℤ) (List.replicate n true ++ List.replicate n false) 0 : ℕ) := by
  rw [signed_sum, card_FixSet_eq]

end WilfInvolution
