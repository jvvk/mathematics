import LeanProofs.Slit236.Lemma3ii
import LeanProofs.Slit236.Lemma4Rec

/-!
# Stanley's Problems 236–237: Lemma 4(ii), the labelled count for positive partial increments

Lemma 3(ii) with weights (`sum_pos_eq_Fs`): labelled words on `0, …, K-1` with positive partial increments and sets of
canonically read cycles of positive increment on those labels. The sets of cycles are sorted by the note's order
(increasing slope, then decreasing root) to give the word; the word is cut into its sorted cycles by `exists_sorted`,
uniquely by `sorted_unique`. With the generic labelled count of `Count.lean` this gives `K! W⁺_K = Φ⁺(K)`
(`factorial_WK2`) and the recursion from the cycle holding the largest label (`WK2_rec`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

section Bijection

variable {R : Type*} [CommRing R] {incA : A → ℤ} {wa : A → R}

/-- The note's order as a Boolean comparison, for sorting. -/
noncomputable def sle (f : A × ℕ → ℤ) (c d : List (A × ℕ)) : Bool :=
  decide (slope f c < slope f d ∨ (slope f c = slope f d ∧ root d ≤ root c))

lemma sle_trans (f : A × ℕ → ℤ) (a b c : List (A × ℕ)) : sle f a b = true → sle f b c = true → sle f a c = true := by
  simp only [sle, decide_eq_true_eq]
  rintro (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, by omega⟩

lemma sle_total (f : A × ℕ → ℤ) (a b : List (A × ℕ)) : (sle f a b || sle f b a) = true := by
  simp only [sle, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (slope f a) (slope f b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (root b) (root a) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

lemma sle_of_srel {f : A × ℕ → ℤ} {c d : List (A × ℕ)} (h : SRel f c d) : sle f c d = true := by
  simp only [sle, decide_eq_true_eq]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, h'.le⟩

lemma not_srel_of_sle {f : A × ℕ → ℤ} {c d : List (A × ℕ)} (h1 : sle f c d = true) (h2 : sle f d c = true) :
    ¬ SRel f c d := by
  simp only [sle, decide_eq_true_eq] at h1 h2
  rintro (h | ⟨h, h'⟩)
  · rcases h2 with h2 | ⟨h2, -⟩
    · exact lt_asymm h h2
    · exact (ne_of_lt h) h2.symm
  · rcases h2 with h2 | ⟨-, h2'⟩
    · exact (ne_of_lt h2) h.symm
    · omega

lemma nodup_of_sorted {f : A × ℕ → ℤ} {L : List (List (A × ℕ))} (h : Sorted f L) : L.Nodup :=
  h.imp fun {c d} hcd e => by
    subst e
    rcases hcd with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2

lemma inc_rotate_gen {γ : Type*} (f : γ → ℤ) (u : List γ) (r : ℕ) : inc f (u.rotate r) = inc f u := by
  simp only [inc, List.map_rotate]; exact (List.rotate_perm _ r).sum_eq

lemma adj_rotate {γ : Type*} (f : γ → ℤ) (u : List γ) (r : ℕ) : adj f (u.rotate r) = adj f u := by
  funext x; simp only [adj, List.length_rotate, inc_rotate_gen]

/-- The sorted cycles of a word with positive partial increments. -/
noncomputable def cyc2 (f : A × ℕ → ℤ) (v : List (A × ℕ)) : List (List (A × ℕ)) := by
  classical
  exact if h : Pos f v ∧ (v.map Prod.snd).Nodup then (exists_sorted (f := f) v.length v le_rfl h.1 h.2).choose
    else []

lemma cyc2_spec {f : A × ℕ → ℤ} {v : List (A × ℕ)} (hp : Pos f v) (hnd : (v.map Prod.snd).Nodup) :
    (∀ c ∈ cyc2 f v, PCan f c) ∧ Sorted f (cyc2 f v) ∧ (cyc2 f v).flatten = v := by
  classical
  unfold cyc2
  rw [dif_pos ⟨hp, hnd⟩]
  exact (exists_sorted (f := f) v.length v le_rfl hp hnd).choose_spec

open Classical in
/-- A list of the cycles of a set, sorted by the note's order, is sorted. -/
lemma sorted_of_sle {f : A × ℕ → ℤ} {X : Finset (List (A × ℕ))} {T : Finset ℕ} (hX : X ∈ Str (PCan f) T)
    {M : List (List (A × ℕ))} (hmem : ∀ c, c ∈ M ↔ c ∈ X) (hMnd : M.Nodup)
    (hM : M.Pairwise (fun a b => sle f a b = true)) : Sorted f M := by
  refine (hM.and hMnd).imp_of_mem fun {c d} hc hd ⟨h1, h2⟩ => ?_
  simp only [sle, decide_eq_true_eq] at h1
  rcases h1 with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, lt_of_le_of_ne h' (root_ne_of_Str hX ((hmem d).1 hd) ((hmem c).1 hc) (Ne.symm h2))⟩

open Classical in
/-- **Lemma 3(ii) with weights**: labelled words with positive partial increments on `0, …, K-1` and sets of cycles
of positive increment on those labels. -/
theorem sum_pos_eq_Fs (K : ℕ) :
    ∑ v ∈ (LW A (Finset.range K)).filter (Pos (fA incA)), wW wa (v.map Prod.fst) =
      Fs (wW wa) (PCan (fA incA)) (Finset.range K) := by
  classical
  set f := fA incA
  unfold Fs
  refine Finset.sum_bij' (fun v _ => (cyc2 f v).toFinset)
    (fun X _ => (X.toList.mergeSort (sle f)).flatten) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hc, hs, hflat⟩ := cyc2_spec hv.2 (mem_LW.1 hv.1).2.1
    set L := cyc2 f v
    have hnd' : (L.flatten.map Prod.snd).Nodup := by rw [hflat]; exact (mem_LW.1 hv.1).2.1
    have hdis := disjoint_of_nodup_flatten hnd'
    rw [mem_Str]
    refine ⟨fun c hc' => ?_, fun c hc' d hd hcd => hdis.2 c (List.mem_toFinset.1 hc') d (List.mem_toFinset.1 hd) hcd, ?_⟩
    · have hc'' := List.mem_toFinset.1 hc'
      exact ⟨hc c hc'', ne_nil_of_pcan (hc c hc''), hdis.1 c hc''⟩
    · rw [← lset_flatten, hflat, lset_of_mem_LW hv.1]
  · intro X hX
    have hX' := (mem_Str _).1 hX
    set M := X.toList.mergeSort (sle f)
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
    have hsorted : Sorted f M := sorted_of_sle hX hmem hMnd (List.pairwise_mergeSort (sle_trans f) (sle_total f) _)
    rw [Finset.mem_filter, mem_LW]
    refine ⟨⟨?_, hlab, fun x hx => ?_⟩, pos_of_sorted (fun c hc => (hX'.1 c ((hmem c).1 hc)).1) hsorted⟩
    · rw [← List.length_map Prod.snd, ← List.toFinset_card_of_nodup hlab]
      have : (M.flatten.map Prod.snd).toFinset = lset M.flatten := rfl
      rw [this, lset_flatten, hMfin, hX'.2.2]
    · have : x.2 ∈ lset M.flatten := by simp only [lset, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
      rwa [lset_flatten, hMfin, hX'.2.2] at this
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hc, hs, hflat⟩ := cyc2_spec hv.2 (mem_LW.1 hv.1).2.1
    set L := cyc2 f v
    have hLnd : L.Nodup := nodup_of_sorted hs
    have hsort : L.toFinset.toList.mergeSort (sle f) = L := by
      refine List.Perm.eq_of_pairwise (le := fun a b => sle f a b = true) (fun a b ha hb h1 h2 => ?_)
        (List.pairwise_mergeSort (sle_trans f) (sle_total f) _) (hs.imp sle_of_srel)
        ((List.mergeSort_perm _ _).trans (List.toFinset_toList hLnd))
      have ha' : a ∈ L := by
        have := (List.mergeSort_perm (L.toFinset.toList) (sle f)).subset ha
        rwa [Finset.mem_toList, List.mem_toFinset] at this
      by_contra hab
      have hsym : L.Pairwise (fun c d => SRel f c d ∨ SRel f d c) := hs.imp Or.inl
      have : Std.Symm (fun c d : List (A × ℕ) => SRel f c d ∨ SRel f d c) := ⟨fun a b h => h.symm⟩
      rcases List.Pairwise.forall hsym ha' hb hab with h | h
      · exact not_srel_of_sle h1 h2 h
      · exact not_srel_of_sle h2 h1 h
    show (L.toFinset.toList.mergeSort (sle f)).flatten = v
    rw [hsort, hflat]
  · intro X hX
    have hX' := (mem_Str _).1 hX
    set M := X.toList.mergeSort (sle f)
    have hperm : M.Perm X.toList := List.mergeSort_perm _ _
    have hmem : ∀ c, c ∈ M ↔ c ∈ X := fun c => by rw [hperm.mem_iff, Finset.mem_toList]
    have hMnd : M.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList X)
    have hsorted : Sorted f M := sorted_of_sle hX hmem hMnd (List.pairwise_mergeSort (sle_trans f) (sle_total f) _)
    have hMc : ∀ c ∈ M, PCan f c := fun c hc => (hX'.1 c ((hmem c).1 hc)).1
    have hlab : (M.flatten.map Prod.snd).Nodup := by
      rw [List.map_flatten, List.nodup_flatten, List.pairwise_map]
      refine ⟨fun l hl => ?_, hMnd.pairwise_of_forall_ne fun c hc d hd hcd => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact (hX'.1 c ((hmem c).1 hc)).2.2
      · have := hX'.2.1 c ((hmem c).1 hc) d ((hmem d).1 hd) hcd
        simp only [lset] at this
        exact List.disjoint_toFinset_iff_disjoint.1 this
    obtain ⟨hc2, hs2, hflat2⟩ := cyc2_spec (pos_of_sorted hMc hsorted) hlab
    have key : cyc2 f M.flatten = M :=
      sorted_unique _ _ _ le_rfl hc2 hs2 hMc hsorted (by rw [hflat2]; exact hlab) hflat2
    show (cyc2 f (M.flatten)).toFinset = X
    rw [key]
    ext c; rw [List.mem_toFinset, hmem]
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨-, hs, hflat⟩ := cyc2_spec hv.2 (mem_LW.1 hv.1).2.1
    set L := cyc2 f v
    rw [swt, List.prod_toFinset _ (nodup_of_sorted hs)]
    conv_lhs => rw [← hflat]
    rw [List.map_flatten, wW_flatten, List.map_map]
    rfl

end Bijection

section Assembly

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (incA : A → ℤ) (wa : A → R)

/-- Positive partial increments of an unlabelled word. -/
def PosA (u : List A) : Prop := ∀ i, 0 < i → i ≤ u.length → 0 < inc incA (u.take i)

open Classical in
/-- Weighted words of `K` atoms with positive partial increments. -/
noncomputable def WK2 (K : ℕ) : R := ∑ u ∈ (AW A K).filter (PosA incA), wW wa u

open Classical in
/-- Weighted words of `k` atoms with positive increment. -/
noncomputable def E2 (k : ℕ) : R := Ek (wW wa) (fun u => 0 < inc incA u) k

variable {incA wa}

lemma pos_fA (v : List (A × ℕ)) : Pos (fA incA) v ↔ PosA incA (v.map Prod.fst) := by
  simp only [Pos, PosA, inc_fA, List.map_take, List.length_map]

open Classical in
/-- **`K! W⁺_K` is the weighted number of sets of cycles of positive increment on `K` labels.** -/
theorem factorial_WK2 (K : ℕ) : (K.factorial : R) * WK2 incA wa K = Phi (wW wa) (fun u => 0 < inc incA u) K := by
  have h1 := sum_pos_eq_Fs (incA := incA) (wa := wa) K
  have h2 := sum_LW (A := A) (Finset.range K) (fun u => if PosA incA u then wW wa u else 0)
  rw [← Finset.sum_filter, Finset.card_range] at h2
  have e : ∑ v ∈ (LW A (Finset.range K)).filter (Pos (fA incA)), wW wa (v.map Prod.fst) =
      ∑ v ∈ (LW A (Finset.range K)).filter (fun v => PosA incA (v.map Prod.fst)), wW wa (v.map Prod.fst) := by
    congr 1; ext v; simp [pos_fA]
  rw [e, h2, nsmul_eq_mul] at h1
  rw [WK2, Finset.sum_filter, h1]
  rw [Fs_eq_Phi (Can := PCan (fA incA)) (w := wW wa) (Q := fun u => 0 < inc incA u)
    wW_rotate (fun u r => by simp only [inc_rotate]) ?_ ?_ K _ (Finset.card_range K)]
  · intro c hc
    rw [← inc_fA]; exact hc.1
  · intro v hv hne hnd
    have hv' : 0 < inc (fA incA) v := by rw [inc_fA]; exact hv
    have h0 : inc (adj (fA incA) v) v = 0 := by rw [inc_adj]; ring
    obtain ⟨r, ⟨hr, hcan⟩, huniq⟩ := exists_unique_canon Prod.snd h0 hne hnd
    refine ⟨r, ⟨hr, by rw [inc_rotate_gen]; exact hv', by rw [adj_rotate]; exact hcan⟩, fun r' hr' => ?_⟩
    exact huniq r' ⟨hr'.1, by rw [← adj_rotate (fA incA) v r']; exact hr'.2.2⟩

/-- **The cycle holding the largest label**: `(K+1) W⁺_{K+1} = ∑_{j ≤ K} E⁺_{j+1} W⁺_{K-j}`. -/
theorem WK2_rec (K : ℕ) : ((K + 1 : ℕ) : R) * WK2 incA wa (K + 1) =
    ∑ j ∈ range (K + 1), E2 incA wa (j + 1) * WK2 incA wa (K - j) := by
  classical
  have hK : (K.factorial : R) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  apply mul_left_cancel₀ hK
  have h1 := factorial_WK2 (incA := incA) (wa := wa) (K + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc] at h1
  rw [← mul_assoc, mul_comm (K.factorial : R), mul_assoc, h1, Phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [← factorial_WK2 (incA := incA) (wa := wa) (K - k), E2]
  have e : (K.choose k : R) * (k.factorial : R) * ((K - k).factorial : R) = (K.factorial : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial (by omega)]
  calc (K.choose k : R) * (k.factorial : R) * Ek (wW wa) (fun u => 0 < inc incA u) (k + 1) *
        (((K - k).factorial : R) * WK2 incA wa (K - k))
      = ((K.choose k : R) * (k.factorial : R) * ((K - k).factorial : R)) *
          (Ek (wW wa) (fun u => 0 < inc incA u) (k + 1) * WK2 incA wa (K - k)) := by ring
    _ = _ := by rw [e]

end Assembly

end Slit236
