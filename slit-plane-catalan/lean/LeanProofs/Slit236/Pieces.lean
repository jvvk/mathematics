import LeanProofs.Slit236.Records

/-!
# Stanley's Problems 236–237: Lemma 3(i), cycle sorting for words of increment `0`

A word of atoms is *balanced* if its partial increments are `≥ 0` and its increment is `0`. Its visits to height `0`
cut it into *primitive* pieces (balanced, nonempty, positive in between), uniquely (`pieces_unique`). An atom starts
at height `0` exactly when it starts a piece, so the note's "least label among the atoms at height `0`" is the least
first label among the pieces.

* A *canonical reading* of a labelled cycle of increment `0` is a balanced word read from a height-`0` position whose
  next label is least: the flattening of a list of pieces whose first piece has the least first label (`IsCyc`).
* `sortWord` (the note's map from cycles to words) concatenates canonical readings in decreasing order of root;
  `unsortWord` (its inverse) cuts the pieces of the word at their record-minimum first labels.
* `unsort_sort`, `sort_unsort`: **Lemma 3(i)**, the two maps are mutually inverse between balanced words with distinct
  labels and lists of canonical readings with decreasing roots (that is, sets of cycles, each read canonically).
-/

namespace Slit236

variable {γ : Type*} (f : γ → ℤ)

/-- Increment of a word. -/
def inc (w : List γ) : ℤ := (w.map f).sum

/-- Partial increments `≥ 0` and increment `0`. -/
def Bal (w : List γ) : Prop := (∀ k, 0 ≤ inc f (w.take k)) ∧ inc f w = 0

/-- A primitive piece: balanced, nonempty, back at height `0` only at its end. -/
def Prim (p : List γ) : Prop := p ≠ [] ∧ inc f p = 0 ∧ ∀ k, 0 < k → k < p.length → 0 < inc f (p.take k)

variable {f}

lemma inc_append (u v : List γ) : inc f (u ++ v) = inc f u + inc f v := by simp [inc]

lemma inc_nil : inc f ([] : List γ) = 0 := by simp [inc]

lemma bal_nil : Bal f ([] : List γ) := ⟨fun k => by simp [inc], by simp [inc]⟩

lemma bal_append {u v : List γ} (hu : Bal f u) (hv : Bal f v) : Bal f (u ++ v) := by
  refine ⟨fun k => ?_, by rw [inc_append, hu.2, hv.2, add_zero]⟩
  rw [List.take_append, inc_append]
  by_cases hk : k ≤ u.length
  · rw [show k - u.length = 0 by omega, List.take_zero, inc_nil, add_zero]; exact hu.1 k
  · rw [List.take_of_length_le (by omega : u.length ≤ k), hu.2, zero_add]; exact hv.1 _

lemma bal_flatten : ∀ ps : List (List γ), (∀ p ∈ ps, Bal f p) → Bal f ps.flatten
  | [], _ => bal_nil
  | p :: ps, h => by
    rw [List.flatten_cons]
    exact bal_append (h p (by simp)) (bal_flatten ps fun q hq => h q (by simp [hq]))

lemma prim_bal {p : List γ} (h : Prim f p) : Bal f p := by
  refine ⟨fun k => ?_, h.2.1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [inc]
  · by_cases hkl : k < p.length
    · exact (h.2.2 k hk hkl).le
    · rw [List.take_of_length_le (by omega)]; exact h.2.1.ge

lemma prim_prefix {p p' r r' : List γ} (hp : Prim f p) (hp' : Prim f p') (e : p ++ r = p' ++ r') : p = p' := by
  have key : ∀ {a b c d : List γ}, Prim f a → Prim f b → a ++ c = b ++ d → ¬ a.length < b.length := by
    intro a b c d ha hb e hlt
    have h1 : (a ++ c).take a.length = a := by simp
    have h2 : (b ++ d).take a.length = b.take a.length := List.take_append_of_le_length hlt.le
    rw [e, h2] at h1
    have hpos := hb.2.2 a.length (List.length_pos_of_ne_nil ha.1) hlt
    rw [h1, ha.2.1] at hpos
    exact lt_irrefl _ hpos
  have hl : p.length = p'.length := by
    have := key hp hp' e; have := key hp' hp e.symm; omega
  exact (List.append_inj e hl).1

lemma pieces_unique : ∀ ps ps' : List (List γ), (∀ p ∈ ps, Prim f p) → (∀ p ∈ ps', Prim f p) →
    ps.flatten = ps'.flatten → ps = ps'
  | [], [], _, _, _ => rfl
  | [], p' :: _, _, h', e => by
    exfalso; have := (h' p' (by simp)).1; simp at e; exact this e.1
  | p :: _, [], h, _, e => by
    exfalso; have := (h p (by simp)).1; simp at e; exact this e.1
  | p :: ps, p' :: ps', h, h', e => by
    simp only [List.flatten_cons] at e
    have hpp := prim_prefix (h p (by simp)) (h' p' (by simp)) e
    subst hpp
    rw [pieces_unique ps ps' (fun q hq => h q (by simp [hq])) (fun q hq => h' q (by simp [hq]))
      (List.append_cancel_left e)]

lemma exists_pieces : ∀ n (w : List γ), w.length = n → Bal f w → ∃ ps : List (List γ), (∀ p ∈ ps, Prim f p) ∧ ps.flatten = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hw
  by_cases hne : w = []
  · subst hne; exact ⟨[], by simp, rfl⟩
  have hex : ∃ k, 0 < k ∧ inc f (w.take k) = 0 := ⟨w.length, List.length_pos_of_ne_nil hne, by simpa using hw.2⟩
  classical
  set k := Nat.find hex with hk
  have hkspec := Nat.find_spec hex
  have hkle : k ≤ w.length := Nat.find_min' hex ⟨List.length_pos_of_ne_nil hne, by simpa using hw.2⟩
  have hprim : Prim f (w.take k) := by
    refine ⟨?_, hkspec.2, fun j hj hjk => ?_⟩
    · intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> [omega; exact hne h]
    · rw [List.length_take] at hjk
      rw [List.take_take, min_eq_left (by omega)]
      have hmin := Nat.find_min hex (show j < k by omega)
      have := hw.1 j
      rcases this.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨hj, h.symm⟩ hmin
  have hrest : Bal f (w.drop k) := by
    refine ⟨fun j => ?_, ?_⟩
    · have e : w.take (k + j) = w.take k ++ (w.drop k).take j := List.take_add ..
      have := hw.1 (k + j)
      rw [e, inc_append, hkspec.2, zero_add] at this
      exact this
    · have e := List.take_append_drop k w
      have := hw.2
      rw [← e, inc_append, hkspec.2, zero_add] at this
      exact this
  obtain ⟨ps, hps, hflat⟩ := ih (w.drop k).length (by rw [List.length_drop]; omega) _ rfl hrest
  exact ⟨w.take k :: ps, fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hprim
    · exact hps p hp, by rw [List.flatten_cons, hflat, List.take_append_drop]⟩

open Classical in
/-- The pieces of a balanced word between its visits to height `0`. -/
noncomputable def pieces (w : List γ) : List (List γ) :=
  if h : Bal f w then Classical.choose (exists_pieces _ w rfl h) else []

lemma pieces_spec {w : List γ} (h : Bal f w) : (∀ p ∈ pieces (f := f) w, Prim f p) ∧ (pieces (f := f) w).flatten = w := by
  unfold pieces; rw [dif_pos h]; exact Classical.choose_spec (exists_pieces _ w rfl h)

lemma pieces_flatten {ps : List (List γ)} (h : ∀ p ∈ ps, Prim f p) : pieces (f := f) ps.flatten = ps :=
  have hb : Bal f ps.flatten := bal_flatten ps fun p hp => prim_bal (h p hp)
  pieces_unique _ _ (pieces_spec hb).1 h (pieces_spec hb).2

/-! ### Lemma 3(i) -/

variable (lab : γ → ℕ)

/-- The first label of a piece. -/
def plab (p : List γ) : ℕ := match p with
  | [] => 0
  | x :: _ => lab x

/-- The note's map from cycles (read canonically, roots decreasing) to words. -/
def sortWord (cs : List (List γ)) : List γ := cs.flatten

/-- Its inverse: cut the pieces of the word at their record-minimum first labels. -/
noncomputable def unsortWord (w : List γ) : List (List γ) := (cut (plab lab) (pieces (f := f) w)).map List.flatten

lemma plab_sublist : ∀ ps : List (List γ), (∀ p ∈ ps, p ≠ []) → (ps.map (plab lab)).Sublist (ps.flatten.map lab)
  | [], _ => by simp
  | p :: ps, h => by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h p (by simp))
    simp only [List.map_cons, plab, List.flatten_cons, List.cons_append, List.map_append]
    exact ((plab_sublist ps fun q hq => h q (by simp [hq])).trans (List.sublist_append_right _ _)).cons_cons _

/-- **Lemma 3(i), words to cycles and back**: sorting the cycles of a word gives the word. -/
theorem sort_unsort {w : List γ} (h : Bal f w) : sortWord (unsortWord (f := f) lab w) = w := by
  unfold sortWord unsortWord
  rw [← List.flatten_flatten, flatten_cut, (pieces_spec h).2]

/-- The cycles of a word are canonical readings, with decreasing roots. -/
theorem unsort_valid {w : List γ} (h : Bal f w) (hnd : (w.map lab).Nodup) :
    (∀ pc ∈ cut (plab lab) (pieces (f := f) w), (∀ p ∈ pc, Prim f p) ∧ IsCyc (plab lab) pc) ∧
      List.IsChain (fun c d => hkey (plab lab) d < hkey (plab lab) c) (cut (plab lab) (pieces (f := f) w)) := by
  have hsp := pieces_spec h
  refine ⟨fun pc hpc => ⟨fun p hp => hsp.1 p ?_, isCyc_cut _ _ pc hpc⟩, chain_cut _ _ ?_⟩
  · have : p ∈ (cut (plab lab) (pieces (f := f) w)).flatten := List.mem_flatten.2 ⟨pc, hpc, hp⟩
    rwa [flatten_cut] at this
  · have hsub := plab_sublist lab (pieces (f := f) w) fun p hp => (hsp.1 p hp).1
    rw [hsp.2] at hsub
    exact hsub.nodup hnd

/-- **Lemma 3(i), cycles to words and back**: the cycles of the sorted word are the given cycles. -/
theorem unsort_sort (PC : List (List (List γ)))
    (hPC : ∀ pc ∈ PC, (∀ p ∈ pc, Prim f p) ∧ IsCyc (plab lab) pc)
    (hch : List.IsChain (fun c d => hkey (plab lab) d < hkey (plab lab) c) PC) :
    unsortWord (f := f) lab (sortWord (PC.map List.flatten)) = PC.map List.flatten := by
  unfold sortWord unsortWord
  have e : (PC.map List.flatten).flatten = PC.flatten.flatten := by simp [List.flatten_flatten]
  rw [e, pieces_flatten (ps := PC.flatten) (fun p hp => by
    obtain ⟨pc, hpc, hp⟩ := List.mem_flatten.1 hp
    exact (hPC pc hpc).1 p hp)]
  rw [cut_flatten _ PC (fun pc hpc => (hPC pc hpc).2) hch]

end Slit236
