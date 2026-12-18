import LeanProofs.WilfInvolution.Split

/-!
# Wilf's identity for even `k = 2m`

`wilf_even`: for `m ≥ 1` and every `n`,

  `C(2n, n) · cnt₀(UⁿDⁿ) = ∑_{r=0}^{2n} (-1)^r C(2n, r) y(r) y(2n - r)`,

where `y(r)` is the number of involutions of `{0, …, r-1}` with no decreasing subsequence of length `2m+1` and
`cnt₀(UⁿDⁿ)` is the number of walks of signatures with `2m` rows made of `n` up steps then `n` down steps, i.e. the
number of pairs of standard Young tableaux of one shape with `n` cells and at most `2m` rows. By the
Robinson-Schensted correspondence and Schensted's theorem (cited), that number is the number of permutations of
`{1, …, n}` with no increasing subsequence of length `2m+1`, which gives Wilf's identity (W) of the note.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

variable {m : ℕ}

lemma red_only_blue {h : List Event} (hb : ∀ e ∈ h, e.blue = false) (st : State) :
    ∀ t ≤ h.length, (states st h t).2 = st.2 := by
  intro t
  induction t with
  | zero => intro _; rw [states_zero]
  | succ t ih =>
    intro ht
    rw [states_succ _ _ t (by omega)]
    have := hb _ (List.getElem_mem (show t < h.length by omega))
    unfold Event.next
    split_ifs with h1 h2
    · exact ih (by omega)
    · rw [this] at h2; exact absurd h2 (by simp)
    · exact ih (by omega)

lemma stdStart_eta (m : ℕ) : ((stdStart m).1, (stdStart m).2) = stdStart m := rfl

/-- **Red walks do not depend on a large enough alphabet.** -/
lemma RW1_eq (r B : ℕ) (hB : m + r + 1 ≤ B) : RW1 m B (stdStart m).1 r = (Enc.RedSet m r).card := by
  unfold RW1 Enc.RedSet
  congr 1; ext h
  simp only [Finset.mem_filter, mem_listsOf, stdStart_eta]
  constructor
  · rintro ⟨⟨hlen, -⟩, hb, hl, hret⟩
    refine ⟨⟨hlen, fun e he => ?_⟩, hb, hl, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
      rw [mem_evSet]; have := hist_bound hl t ht; rwa [hlen] at this
    · ext z
      · exact congrFun hret z
      · rw [← hlen, red_only_blue hb _ _ le_rfl]
  · rintro ⟨⟨hlen, -⟩, hb, hl, hret⟩
    refine ⟨⟨hlen, fun e he => ?_⟩, hb, hl, by rw [hret]⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    rw [mem_evSet]; have := hist_bound hl t ht; rw [hlen] at this; omega

lemma states_flip (st : State) (h : List Event) : ∀ t ≤ h.length,
    states st.swap (h.map Event.flip) t = (states st h t).swap := by
  intro t
  induction t with
  | zero => intro _; rw [states_zero, states_zero]
  | succ t ih =>
    intro ht
    rw [states_succ _ _ t (by simp; omega), states_succ _ _ t (by omega), ih (by omega), List.getElem_map]
    exact next_flip _ _

lemma legal_flip_hist (st : State) (h : List Event) : Legal st.swap (h.map Event.flip) ↔ Legal st h := by
  constructor
  · intro hl t ht
    have := hl t (by simp; exact ht)
    rw [states_flip st h t ht.le, List.getElem_map] at this
    exact (legal_flip _ _).1 this
  · intro hl t ht
    simp only [List.length_map] at ht
    rw [states_flip st h t ht.le, List.getElem_map]
    exact (legal_flip _ _).2 (hl t ht)

lemma stdStart_swap (m : ℕ) : (stdStart m).swap = stdStart m := rfl

lemma flip_flip_list (h : List Event) : (h.map Event.flip).map Event.flip = h := by
  rw [List.map_map]; conv_rhs => rw [← List.map_id h]
  apply List.map_congr_left; intro e _; exact flip_flip e

lemma mem_evSet_flip {B : ℕ} {e : Event} : e.flip ∈ evSet B ↔ e ∈ evSet B := by
  rw [mem_evSet, mem_evSet]; rfl

/-- **Blue walks and red walks are equinumerous** (exchange the colours). -/
lemma BW1_eq_RW1 (B r : ℕ) : BW1 m B (stdStart m).2 r = RW1 m B (stdStart m).1 r := by
  unfold BW1 RW1
  simp only [stdStart_eta]
  refine Finset.card_bij (fun h _ => h.map Event.flip) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, mem_listsOf] at hh ⊢
    obtain ⟨⟨hlen, hA⟩, hb, hl, hret⟩ := hh
    refine ⟨⟨by simp [hlen], fun e he => ?_⟩, fun e he => ?_, ?_, ?_⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; exact mem_evSet_flip.2 (hA e' he')
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; simp [Event.flip, hb e' he']
    · rw [← stdStart_swap m]; exact (legal_flip_hist _ _).2 hl
    · rw [← stdStart_swap m, states_flip _ _ _ (by omega)]
      exact hret
  · intro a _ b _ hab
    have := congrArg (List.map Event.flip) hab; rwa [flip_flip_list, flip_flip_list] at this
  · intro h hh
    simp only [Finset.mem_filter, mem_listsOf] at hh
    obtain ⟨⟨hlen, hA⟩, hb, hl, hret⟩ := hh
    refine ⟨h.map Event.flip, ?_, flip_flip_list h⟩
    simp only [Finset.mem_filter, mem_listsOf]
    refine ⟨⟨by simp [hlen], fun e he => ?_⟩, fun e he => ?_, ?_, ?_⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; exact mem_evSet_flip.2 (hA e' he')
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; simp [Event.flip, hb e' he']
    · rw [← stdStart_swap m]; exact (legal_flip_hist _ _).2 hl
    · rw [← stdStart_swap m, states_flip _ _ _ (by omega)]
      exact hret

/-- The count of the note: involutions with no decreasing subsequence of length `2m+1`. -/
noncomputable def y (m r : ℕ) : ℕ := (Enc.InvSet m r).card

/-- **Wilf's identity for even `k = 2m`** (Sections 2-6 of the note, all formalised). -/
theorem wilf_even (m n : ℕ) (hm : 0 < m) :
    (((2 * n).choose n * cnt (0 : Fin (2 * m) → ℤ) (List.replicate n true ++ List.replicate n false) 0 : ℕ) : ℤ) =
      ∑ r ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ r * ((2 * n).choose r : ℤ) * (y m r : ℤ) * (y m (2 * n - r) : ℤ) := by
  rw [← signed_sum_eq m n]
  have hHS : ∑ h ∈ HistSet m (2 * n), (-1 : ℤ) ^ redEvents h = HS m (m + 2 * n + 1) ((stdStart m).1, (stdStart m).2) (2 * n) := rfl
  rw [hHS, HS_split]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ 2 * n := by simp at hr; omega
  rw [RW1_eq r _ (by omega), BW1_eq_RW1, RW1_eq (2 * n - r) _ (by omega), y, y,
    Enc.card_inv_eq m r hm, Enc.card_inv_eq m (2 * n - r) hm]

end WilfInvolution
