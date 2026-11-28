import LeanProofs.Slit236.Count

/-!
# Stanley's Problems 236–237: Lemma 4(i)

For atoms with increment `incA` and weight `wa`, Lemma 3(i) turns labelled balanced words on the labels
`0, …, K-1` into sets of canonical readings partitioning those labels, preserving the weight (`sum_bal_eq_Fs`).
Counting the sets of cycles by `Phi` (Count.lean) then gives the counting formula.
-/

namespace Slit236

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

section Lists

variable {γ : Type*}

/-- Lists whose concatenation has distinct labels have pairwise disjoint label sets. -/
lemma disjoint_of_nodup_flatten {L : List (List (A × ℕ))} (h : (L.flatten.map Prod.snd).Nodup) :
    (∀ c ∈ L, (c.map Prod.snd).Nodup) ∧ ∀ c ∈ L, ∀ d ∈ L, c ≠ d → Disjoint (lset c) (lset d) := by
  rw [List.map_flatten, List.nodup_flatten, List.pairwise_map] at h
  refine ⟨fun c hc => h.1 _ (List.mem_map.2 ⟨c, hc, rfl⟩), fun c hc d hd hcd => ?_⟩
  have hs : Std.Symm (fun c d : List (A × ℕ) => (c.map Prod.snd).Disjoint (d.map Prod.snd)) :=
    ⟨fun a b hab => List.disjoint_comm.1 hab⟩
  have := @List.Pairwise.forall _ _ _ hs h.2 c hc d hd hcd
  simp only [lset]
  rw [List.disjoint_toFinset_iff_disjoint]
  exact this

end Lists

section Main

variable {R : Type*} [CommRing R] (incA : A → ℤ) (wa : A → R)

/-- Increment of a labelled atom. -/
def fA (x : A × ℕ) : ℤ := incA x.1

/-- Weight of a word. -/
def wW (u : List A) : R := (u.map wa).prod

/-- The root of a reading: its first label. -/
def root (c : List (A × ℕ)) : ℕ := plab Prod.snd c

/-- The sorting order: decreasing roots. -/
def rle (c d : List (A × ℕ)) : Bool := decide (root d ≤ root c)

variable {incA wa}

lemma root_flatten {pc : List (List (A × ℕ))} (h : IsCyc (plab Prod.snd) pc) (hne : ∀ p ∈ pc, p ≠ []) :
    root pc.flatten = hkey (plab Prod.snd) pc := by
  obtain ⟨hd, tl, rfl, -⟩ := h
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (hne hd (by simp))
  simp [root, plab, hkey]

lemma root_mem_lset {c : List (A × ℕ)} (h : c ≠ []) : root c ∈ lset c := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [root, plab, lset]

lemma lset_flatten (L : List (List (A × ℕ))) : lset L.flatten = L.toFinset.biUnion lset := by
  ext x; simp [lset, List.mem_flatten]

lemma wW_flatten (L : List (List A)) : wW wa L.flatten = (L.map (wW wa)).prod := by
  simp only [wW, List.map_flatten, List.prod_flatten, List.map_map]; rfl

lemma chain_imp_mem {α : Type*} {R S : α → α → Prop} : ∀ {l : List α}, List.IsChain R l →
    (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → List.IsChain S l
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: l, h, H => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨H a (by simp) b (by simp) h.1, chain_imp_mem h.2 fun x hx y hy => H x (by simp [hx]) y (by simp [hy])⟩

lemma pairwise_of_chain_root {L : List (List (A × ℕ))} (h : List.IsChain (fun c d => root d < root c) L) :
    L.Pairwise (fun c d => root d < root c) := by
  have : Trans (fun c d : List (A × ℕ) => root d < root c) (fun c d : List (A × ℕ) => root d < root c)
      (fun c d : List (A × ℕ) => root d < root c) := ⟨fun h1 h2 => lt_trans h2 h1⟩
  exact List.isChain_iff_pairwise.1 h

/-- The cycles of a labelled balanced word: canonical readings with decreasing roots, concatenating to the word. -/
lemma cycles_spec {T : Finset ℕ} {v : List (A × ℕ)} (hv : v ∈ LW A T) (hb : Bal (fA incA) v) :
    (unsortWord (f := fA incA) Prod.snd v).flatten = v ∧
      (∀ c ∈ unsortWord (f := fA incA) Prod.snd v, Canon Prod.snd (fA incA) c ∧ c ≠ []) ∧
      (unsortWord (f := fA incA) Prod.snd v).Pairwise (fun c d => root d < root c) := by
  have hnd := (mem_LW.1 hv).2.1
  have hflat : (unsortWord (f := fA incA) Prod.snd v).flatten = v := sort_unsort Prod.snd hb
  obtain ⟨hPC, hch⟩ := unsort_valid Prod.snd hb hnd
  have hnd' : ((unsortWord (f := fA incA) Prod.snd v).flatten.map Prod.snd).Nodup := by rw [hflat]; exact hnd
  have hdis := disjoint_of_nodup_flatten hnd'
  refine ⟨hflat, fun c hc => ?_, ?_⟩
  · obtain ⟨pc, hpc, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hprim, hcyc⟩ := hPC pc hpc
    refine ⟨(canon_flatten_iff Prod.snd pc hprim (hdis.1 _ hc)).2 hcyc, ?_⟩
    obtain ⟨hd, tl, rfl, -⟩ := hcyc
    simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h => absurd h (hprim hd (by simp)).1
  · apply pairwise_of_chain_root
    unfold unsortWord
    rw [List.isChain_map]
    refine chain_imp_mem hch (fun pc hpc pd hpd h => ?_)
    rw [root_flatten (hPC pc hpc).2 fun p hp => ((hPC pc hpc).1 p hp).1,
      root_flatten (hPC pd hpd).2 fun p hp => ((hPC pd hpd).1 p hp).1]
    exact h

lemma rle_trans (a b c : List (A × ℕ)) : rle a b = true → rle b c = true → rle a c = true := by
  simp only [rle, decide_eq_true_eq]; omega

lemma rle_total (a b : List (A × ℕ)) : (rle a b || rle b a) = true := by
  simp only [rle, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Distinct cycles of a set of cycles have distinct roots. -/
lemma root_ne_of_Str {Can : List (A × ℕ) → Prop} [DecidablePred Can] {S : Finset ℕ} {X : Finset (List (A × ℕ))} (hX : X ∈ Str Can S)
    {c d : List (A × ℕ)} (hc : c ∈ X) (hd : d ∈ X) (hcd : c ≠ d) : root c ≠ root d := by
  have hX' := (mem_Str Can).1 hX
  intro e
  exact Finset.disjoint_left.1 (hX'.2.1 c hc d hd hcd) (root_mem_lset (hX'.1 c hc).2.1)
    (e ▸ root_mem_lset (hX'.1 d hd).2.1)

open Classical in
/-- **Lemma 3(i) with weights**: labelled balanced words on `0, …, K-1` and sets of cycles on those labels. -/
theorem sum_bal_eq_Fs (K : ℕ) :
    ∑ v ∈ (LW A (Finset.range K)).filter (Bal (fA incA)), wW wa (v.map Prod.fst) =
      Fs (wW wa) (Canon Prod.snd (fA incA)) (Finset.range K) := by
  classical
  unfold Fs
  refine Finset.sum_bij' (fun v _ => (unsortWord (f := fA incA) Prod.snd v).toFinset)
    (fun X _ => (X.toList.mergeSort rle).flatten) ?_ ?_ ?_ ?_ ?_
  · -- the cycles of a word form a set of cycles
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hflat, hcan, hpw⟩ := cycles_spec hv.1 hv.2
    set L := unsortWord (f := fA incA) Prod.snd v
    have hnd' : (L.flatten.map Prod.snd).Nodup := by rw [hflat]; exact (mem_LW.1 hv.1).2.1
    have hdis := disjoint_of_nodup_flatten hnd'
    rw [mem_Str]
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => hdis.2 c (List.mem_toFinset.1 hc) d (List.mem_toFinset.1 hd) hcd, ?_⟩
    · have hc' := List.mem_toFinset.1 hc
      exact ⟨(hcan c hc').1, (hcan c hc').2, hdis.1 c hc'⟩
    · rw [← lset_flatten, hflat, lset_of_mem_LW hv.1]
  · -- sorting a set of cycles gives a labelled balanced word
    intro X hX
    have hX' := (mem_Str _).1 hX
    set M := X.toList.mergeSort rle
    have hperm : M.Perm X.toList := List.mergeSort_perm _ _
    have hmem : ∀ c, c ∈ M ↔ c ∈ X := fun c => by rw [hperm.mem_iff, Finset.mem_toList]
    have hMnd : M.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList X)
    have hlab : (M.flatten.map Prod.snd).Nodup := by
      rw [List.map_flatten, List.nodup_flatten, List.pairwise_map]
      refine ⟨fun l hl => ?_, hMnd.pairwise_of_forall_ne fun c hc d hd hcd => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact (hX'.1 c ((hmem c).1 hc)).2.2
      · have := hX'.2.1 c ((hmem c).1 hc) d ((hmem d).1 hd) hcd
        simp only [lset] at this
        exact List.disjoint_toFinset_iff_disjoint.1 this
    have hMfin : M.toFinset = X := by
      ext c; rw [List.mem_toFinset, hmem]
    rw [Finset.mem_filter, mem_LW]
    refine ⟨⟨?_, hlab, fun x hx => ?_⟩, bal_flatten M fun c hc => (hX'.1 c ((hmem c).1 hc)).1.choose_spec.1⟩
    · rw [← List.length_map Prod.snd, ← List.toFinset_card_of_nodup hlab]
      have : (M.flatten.map Prod.snd).toFinset = lset M.flatten := rfl
      rw [this, lset_flatten, hMfin, hX'.2.2]
    · have : x.2 ∈ lset M.flatten := by simp only [lset, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
      rwa [lset_flatten, hMfin, hX'.2.2] at this
  · -- sorting the cycles of a word gives back the word
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hflat, hcan, hpw⟩ := cycles_spec hv.1 hv.2
    set L := unsortWord (f := fA incA) Prod.snd v
    have hLnd : L.Nodup := hpw.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
    have hsort : L.toFinset.toList.mergeSort rle = L := by
      refine List.Perm.eq_of_pairwise (le := fun a b => rle a b = true) (fun a b ha hb h1 h2 => ?_)
        (List.pairwise_mergeSort rle_trans rle_total _) (hpw.imp fun h => ?_)
        ((List.mergeSort_perm _ _).trans (List.toFinset_toList hLnd))
      · simp only [rle, decide_eq_true_eq] at h1 h2
        have ha' : a ∈ L := by
          have := (List.mergeSort_perm (L.toFinset.toList) rle).subset ha
          rwa [Finset.mem_toList, List.mem_toFinset] at this
        have hne : L.Pairwise (fun c d => root c ≠ root d) := hpw.imp fun h => (ne_of_lt h).symm
        have : Std.Symm (fun c d : List (A × ℕ) => root c ≠ root d) := ⟨fun a b h => Ne.symm h⟩
        by_contra hab
        exact List.Pairwise.forall hne ha' hb hab (le_antisymm h2 h1)
      · simp only [rle, decide_eq_true_eq]; omega
    show (L.toFinset.toList.mergeSort rle).flatten = v
    rw [hsort, hflat]
  · -- the cycles of a sorted set of cycles are the set
    intro X hX
    have hX' := (mem_Str _).1 hX
    set M := X.toList.mergeSort rle
    have hperm : M.Perm X.toList := List.mergeSort_perm _ _
    have hmem : ∀ c, c ∈ M ↔ c ∈ X := fun c => by rw [hperm.mem_iff, Finset.mem_toList]
    have hbal : ∀ c ∈ M, Bal (fA incA) c := fun c hc => (hX'.1 c ((hmem c).1 hc)).1.choose_spec.1
    set PC := M.map (pieces (f := fA incA))
    have hPCM : PC.map List.flatten = M := by
      simp only [PC, List.map_map]
      conv_rhs => rw [← List.map_id M]
      exact List.map_congr_left fun c hc => (pieces_spec (hbal c hc)).2
    have hPC : ∀ pc ∈ PC, (∀ p ∈ pc, Prim (fA incA) p) ∧ IsCyc (plab Prod.snd) pc := by
      intro pc hpc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpc
      have hcX := (hmem c).1 hc
      exact ⟨(pieces_spec (hbal c hc)).1,
        (canon_iff_isCyc Prod.snd (hbal c hc) (hX'.1 c hcX).2.2).1 (hX'.1 c hcX).1⟩
    have hrootPC : ∀ pc ∈ PC, hkey (plab Prod.snd) pc = root pc.flatten := fun pc hpc =>
      (root_flatten (hPC pc hpc).2 fun p hp => ((hPC pc hpc).1 p hp).1).symm
    have hch : List.IsChain (fun c d => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c) PC := by
      have hpwM : M.Pairwise (fun c d => root d < root c) := by
        have h0 := List.pairwise_mergeSort rle_trans rle_total X.toList
        have hMnd : M.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList X)
        refine (h0.and hMnd).imp_of_mem fun {c d} hc hd ⟨h1, h2⟩ => ?_
        simp only [rle, decide_eq_true_eq] at h1
        exact lt_of_le_of_ne h1 (root_ne_of_Str hX ((hmem d).1 hd) ((hmem c).1 hc) (Ne.symm h2))
      have hpwPC : PC.Pairwise (fun c d => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c) := by
        rw [← hPCM, List.pairwise_map] at hpwM
        exact hpwM.imp_of_mem fun {c d} hc hd h => by rw [hrootPC c hc, hrootPC d hd]; exact h
      have : Trans (fun c d : List (List (A × ℕ)) => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c)
          (fun c d : List (List (A × ℕ)) => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c)
          (fun c d : List (List (A × ℕ)) => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c) :=
        ⟨fun h1 h2 => lt_trans h2 h1⟩
      exact List.isChain_iff_pairwise.2 hpwPC
    have key := unsort_sort Prod.snd PC hPC hch
    rw [hPCM] at key
    show (unsortWord (f := fA incA) Prod.snd (sortWord M)).toFinset = X
    rw [key]
    ext c; rw [List.mem_toFinset, hmem]
  · -- the weights agree
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hflat, -, hpw⟩ := cycles_spec hv.1 hv.2
    set L := unsortWord (f := fA incA) Prod.snd v
    have hLnd : L.Nodup := hpw.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
    rw [swt, List.prod_toFinset _ hLnd]
    conv_lhs => rw [← hflat]
    rw [List.map_flatten, wW_flatten, List.map_map]
    rfl

end Main

/-! ### Labelled count of balanced words -/

section Assembly

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (incA : A → ℤ) (wa : A → R)

open Classical in
/-- Weighted balanced words of `K` atoms. -/
noncomputable def WK (K : ℕ) : R := ∑ u ∈ (AW A K).filter (Bal incA), wW wa u

/-- Weighted words of `k` atoms with increment `0`. -/
noncomputable def E0 (k : ℕ) : R := Ek (wW wa) (fun u => inc incA u = 0) k

variable {incA wa}

lemma inc_fA (v : List (A × ℕ)) : inc (fA incA) v = inc incA (v.map Prod.fst) := by
  simp [inc, fA, List.map_map]; rfl

lemma bal_fA (v : List (A × ℕ)) : Bal (fA incA) v ↔ Bal incA (v.map Prod.fst) := by
  simp only [Bal, inc_fA, List.map_take]

lemma wW_rotate (u : List A) (r : ℕ) : wW wa (u.rotate r) = wW wa u := by
  simp only [wW, List.map_rotate]; exact ((List.rotate_perm _ r)).prod_eq

lemma inc_rotate (u : List A) (r : ℕ) : inc incA (u.rotate r) = inc incA u := by
  simp only [inc, List.map_rotate]; exact ((List.rotate_perm _ r)).sum_eq

open Classical in
/-- **`K! W_K` is the weighted number of sets of cycles on `K` labels.** -/
theorem factorial_WK (K : ℕ) : (K.factorial : R) * WK incA wa K = Phi (wW wa) (fun u => inc incA u = 0) K := by
  have h1 := sum_bal_eq_Fs (incA := incA) (wa := wa) K
  have h2 := sum_LW (A := A) (Finset.range K) (fun u => if Bal incA u then wW wa u else 0)
  rw [← Finset.sum_filter, Finset.card_range] at h2
  have e : ∑ v ∈ (LW A (Finset.range K)).filter (Bal (fA incA)), wW wa (v.map Prod.fst) =
      ∑ v ∈ (LW A (Finset.range K)).filter (fun v => Bal incA (v.map Prod.fst)), wW wa (v.map Prod.fst) := by
    congr 1; ext v; simp [bal_fA]
  rw [e, h2, nsmul_eq_mul] at h1
  rw [WK, Finset.sum_filter, h1]
  rw [Fs_eq_Phi (Can := Canon Prod.snd (fA incA)) (w := wW wa) (Q := fun u => inc incA u = 0)
    wW_rotate (fun u r => by simp only [inc_rotate]) ?_ ?_ K _ (Finset.card_range K)]
  · intro c hc
    obtain ⟨_, hb, _⟩ := hc
    rw [← inc_fA]; exact hb.2
  · intro v hv hne hnd
    exact exists_unique_canon Prod.snd (f := fA incA) (by rw [inc_fA]; exact hv) hne hnd

end Assembly

end Slit236
