import LeanProofs.Slit236.Faces

/-!
# Stanley's Problems 236–237: Lemma 3(ii), cycle sorting for positive partial increments

A cycle of positive increment is read canonically for its adjusted increments (`PCan`). The note concatenates the
cycles in increasing order of slope, and among cycles of equal slope in decreasing order of root (`Sorted`). We prove
the three facts that make this a bijection between labelled words with positive partial increments and sets of
labelled cycles of positive increment:

* `pos_of_sorted`: the concatenation of a sorted list of canonical cycles has positive partial increments;
* `exists_sorted`: every word with positive partial increments and distinct labels is such a concatenation: cut off
  the first face of its convex minorant (`exists_split`), sort that face into cycles by Lemma 3(i) for the face's
  adjusted increments, and recurse on the rest, whose slopes are larger;
* `sorted_unique`: the sorted list is determined by its concatenation: the cycles of least slope concatenate to the
  first face (`split_unique`), they are recovered from it by Lemma 3(i), and the rest by induction.
-/

set_option linter.unusedSectionVars false

namespace Slit236

variable {A : Type*} [Fintype A] [DecidableEq A] (f : A × ℕ → ℤ)

/-- A canonical reading of a cycle of positive increment. -/
def PCan (c : List (A × ℕ)) : Prop := 0 < inc f c ∧ Canon Prod.snd (adj f c) c

/-- The note's order: increasing slope, and decreasing root among equal slopes. -/
def SRel (c d : List (A × ℕ)) : Prop := slope f c < slope f d ∨ (slope f c = slope f d ∧ root d < root c)

/-- Sorted lists of cycles. -/
def Sorted (L : List (List (A × ℕ))) : Prop := L.Pairwise (SRel f)

/-- Positive partial increments. -/
def Pos (w : List (A × ℕ)) : Prop := ∀ i, 0 < i → i ≤ w.length → 0 < inc f (w.take i)

variable {f}

/-! ### Lemma 3(i) for an arbitrary increment function -/

/-- The cycles of a labelled balanced word, for any increment function. -/
lemma cycles_gen {g : A × ℕ → ℤ} {v : List (A × ℕ)} (hnd : (v.map Prod.snd).Nodup) (hb : Bal g v) :
    (unsortWord (f := g) Prod.snd v).flatten = v ∧
      (∀ c ∈ unsortWord (f := g) Prod.snd v, Canon Prod.snd g c ∧ c ≠ []) ∧
      (unsortWord (f := g) Prod.snd v).Pairwise (fun c d => root d < root c) := by
  have hflat : (unsortWord (f := g) Prod.snd v).flatten = v := sort_unsort Prod.snd hb
  obtain ⟨hPC, hch⟩ := unsort_valid Prod.snd hb hnd
  have hnd' : ((unsortWord (f := g) Prod.snd v).flatten.map Prod.snd).Nodup := by rw [hflat]; exact hnd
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

/-- Canonical readings with decreasing roots are recovered from their concatenation. -/
lemma unsort_of_canon {g : A × ℕ → ℤ} {B : List (List (A × ℕ))} (hcan : ∀ c ∈ B, Canon Prod.snd g c)
    (hpw : B.Pairwise (fun c d => root d < root c)) (hnd : (B.flatten.map Prod.snd).Nodup) :
    unsortWord (f := g) Prod.snd B.flatten = B := by
  have hnd1 := (disjoint_of_nodup_flatten hnd).1
  have hbal : ∀ c ∈ B, Bal g c := fun c hc => (hcan c hc).choose_spec.1
  set PC := B.map (pieces (f := g))
  have hPCM : PC.map List.flatten = B := by
    simp only [PC, List.map_map]
    conv_rhs => rw [← List.map_id B]
    exact List.map_congr_left fun c hc => (pieces_spec (hbal c hc)).2
  have hPC : ∀ pc ∈ PC, (∀ p ∈ pc, Prim g p) ∧ IsCyc (plab Prod.snd) pc := by
    intro pc hpc
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpc
    exact ⟨(pieces_spec (hbal c hc)).1, (canon_iff_isCyc Prod.snd (hbal c hc) (hnd1 c hc)).1 (hcan c hc)⟩
  have hrootPC : ∀ pc ∈ PC, hkey (plab Prod.snd) pc = root pc.flatten := fun pc hpc =>
    (root_flatten (hPC pc hpc).2 fun p hp => ((hPC pc hpc).1 p hp).1).symm
  have hch : List.IsChain (fun c d => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c) PC := by
    have hpwPC : PC.Pairwise (fun c d => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c) := by
      rw [← hPCM, List.pairwise_map] at hpw
      exact hpw.imp_of_mem fun {c d} hc hd h => by rw [hrootPC c hc, hrootPC d hd]; exact h
    have : Trans (fun c d : List (List (A × ℕ)) => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c)
        (fun c d : List (List (A × ℕ)) => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c)
        (fun c d : List (List (A × ℕ)) => hkey (plab Prod.snd) d < hkey (plab Prod.snd) c) :=
      ⟨fun h1 h2 => lt_trans h2 h1⟩
    exact List.isChain_iff_pairwise.2 hpwPC
  have key := unsort_sort Prod.snd PC hPC hch
  rw [hPCM] at key
  exact key

/-! ### Cycles and their slopes -/

lemma ne_nil_of_pcan {c : List (A × ℕ)} (h : PCan f c) : c ≠ [] := by
  obtain ⟨-, h0, -, -⟩ := h
  exact List.ne_nil_of_length_pos h0

lemma lin_of_pcan {c : List (A × ℕ)} (h : PCan f c) : Lin f c :=
  ⟨ne_nil_of_pcan h, above_of_bal_adj (ne_nil_of_pcan h) h.2.choose_spec.1⟩

lemma slope_pos_of_pcan {c : List (A × ℕ)} (h : PCan f c) : 0 < slope f c :=
  div_pos (by exact_mod_cast h.1) (len_pos (ne_nil_of_pcan h))

lemma slope_le_of_srel {c d : List (A × ℕ)} (h : SRel f c d) : slope f c ≤ slope f d := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

lemma slope_flatten {p : ℚ} {B : List (List (A × ℕ))} (hB : B ≠ []) (h : ∀ c ∈ B, c ≠ [] ∧ slope f c = p) :
    B.flatten ≠ [] ∧ slope f B.flatten = p := by
  have hne : B.flatten ≠ [] := by
    obtain ⟨c, B', rfl⟩ := List.exists_cons_of_ne_nil hB
    simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun e => absurd e (h c (by simp)).1
  refine ⟨hne, ?_⟩
  rw [slope, inc_flatten_of_slope B h, mul_div_assoc, div_self (len_pos hne).ne', mul_one]

/-- The cycles of least slope come first. -/
lemma blocks (c0 : List (A × ℕ)) (L : List (List (A × ℕ)))
    (h : (c0 :: L).Pairwise (fun c d => slope f c ≤ slope f d)) :
    ∃ B R, c0 :: L = B ++ R ∧ c0 ∈ B ∧ (∀ c ∈ B, slope f c = slope f c0) ∧ ∀ d ∈ R, slope f c0 < slope f d := by
  classical
  set P : List (A × ℕ) → Bool := fun c => decide (slope f c = slope f c0)
  set R := L.dropWhile P with hRdef
  refine ⟨c0 :: L.takeWhile P, R, by simp [R, List.takeWhile_append_dropWhile], by simp, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · simpa [P] using List.mem_takeWhile_imp hc
  · intro d hd
    rw [List.pairwise_cons] at h
    have hsub : R.Sublist L := List.dropWhile_sublist _
    cases hR : R with
    | nil => rw [hR] at hd; simp at hd
    | cons d0 R' =>
      have hd0 : ¬ slope f d0 = slope f c0 := by
        have := List.head_dropWhile_not P (l := L) (by rw [← hRdef, hR]; simp)
        simp only [← hRdef, hR, List.head_cons] at this
        simpa [P] using this
      have hd0L : d0 ∈ L := hsub.subset (by rw [hR]; simp)
      have hlt : slope f c0 < slope f d0 := lt_of_le_of_ne (h.1 d0 hd0L) (Ne.symm hd0)
      rw [hR] at hd hsub
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact hlt
      · have hpw := h.2.sublist hsub
        exact lt_of_lt_of_le hlt ((List.pairwise_cons.1 hpw).1 d hd')

/-- Cycles of slope `p` followed by cycles of larger slope: the first block is the first face. -/
lemma split_of_blocks {p : ℚ} {B R : List (List (A × ℕ))} (hB : ∀ c ∈ B, Lin f c ∧ slope f c = p) (hBne : B ≠ [])
    (hR : ∀ d ∈ R, Lin f d ∧ p < slope f d) : Split f p B.flatten.length (B ++ R).flatten := by
  have hflat := slope_flatten (f := f) hBne fun c hc => ⟨(hB c hc).1.1, (hB c hc).2⟩
  refine ⟨List.length_pos_of_ne_nil hflat.1, by simp, ?_, ?_, ?_⟩
  · refine above_flatten _ fun c hc => ?_
    rcases List.mem_append.1 hc with hc | hc
    · exact ⟨(hB c hc).1, (hB c hc).2.ge⟩
    · exact ⟨(hR c hc).1, (hR c hc).2.le⟩
  · rw [List.flatten_append, List.take_left' rfl]
    exact inc_flatten_of_slope B fun c hc => ⟨(hB c hc).1.1, (hB c hc).2⟩
  · rw [List.flatten_append, List.drop_left' rfl]
    exact sabove_flatten R hR

/-- The decomposition of a sorted list into its first block and the rest. -/
lemma decomp {c0 : List (A × ℕ)} {L : List (List (A × ℕ))} (hc : ∀ c ∈ c0 :: L, PCan f c)
    (hs : Sorted f (c0 :: L)) :
    ∃ B R, c0 :: L = B ++ R ∧ B ≠ [] ∧ Split f (slope f c0) B.flatten.length (c0 :: L).flatten ∧
      (∀ c ∈ B, PCan f c ∧ slope f c = slope f c0) ∧ B.Pairwise (fun c d => root d < root c) ∧
      Sorted f R ∧ (∀ d ∈ R, PCan f d) ∧ R.length < (c0 :: L).length := by
  obtain ⟨B, R, e, h0, hB, hR⟩ := blocks c0 L (hs.imp slope_le_of_srel)
  have hBne : B ≠ [] := List.ne_nil_of_mem h0
  have hmem : ∀ c, c ∈ B ∨ c ∈ R → c ∈ c0 :: L := fun c h => by rw [e]; exact List.mem_append.2 h
  have hs' := hs
  rw [Sorted, e, List.pairwise_append] at hs'
  refine ⟨B, R, e, hBne, ?_, fun c hc' => ⟨hc c (hmem c (Or.inl hc')), hB c hc'⟩, ?_, hs'.2.1, fun d hd => hc d (hmem d (Or.inr hd)), ?_⟩
  · rw [e]
    exact split_of_blocks (fun c hc' => ⟨lin_of_pcan (hc c (hmem c (Or.inl hc'))), hB c hc'⟩) hBne
      (fun d hd => ⟨lin_of_pcan (hc d (hmem d (Or.inr hd))), hR d hd⟩)
  · refine hs'.1.imp_of_mem fun {c d} hcB hdB hcd => ?_
    rcases hcd with h | h
    · rw [hB c hcB, hB d hdB] at h; exact absurd h (lt_irrefl _)
    · exact h.2
  · rw [e, List.length_append]
    have := List.length_pos_of_ne_nil hBne
    omega

/-! ### The three facts -/

/-- **Sorted cycles give positive partial increments.** -/
theorem pos_of_sorted {L : List (List (A × ℕ))} (hc : ∀ c ∈ L, PCan f c) (hs : Sorted f L) : Pos f L.flatten := by
  intro i hi hil
  cases L with
  | nil => simp at hil; omega
  | cons c0 L =>
    have hp := slope_pos_of_pcan (hc c0 (by simp))
    have hA := above_flatten (p := slope f c0) (c0 :: L) fun d hd => ⟨lin_of_pcan (hc d hd), by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact le_rfl
      · exact slope_le_of_srel ((List.pairwise_cons.1 hs).1 d hd)⟩
    have := hA i
    rw [List.length_take, min_eq_left hil] at this
    have : (0 : ℚ) < inc f ((c0 :: L).flatten.take i) :=
      lt_of_lt_of_le (mul_pos hp (by exact_mod_cast hi)) this
    exact_mod_cast this

lemma eq_nil_of_flatten {L : List (List (A × ℕ))} (hc : ∀ c ∈ L, PCan f c) (h : L.flatten = []) : L = [] := by
  rw [List.flatten_eq_nil_iff] at h
  rw [List.eq_nil_iff_forall_not_mem]
  exact fun c hc' => ne_nil_of_pcan (hc c hc') (h c hc')

/-- **The sorted list is determined by its concatenation.** -/
theorem sorted_unique : ∀ (n : ℕ) (L L' : List (List (A × ℕ))), L.length ≤ n → (∀ c ∈ L, PCan f c) → Sorted f L →
    (∀ c ∈ L', PCan f c) → Sorted f L' → (L.flatten.map Prod.snd).Nodup → L.flatten = L'.flatten → L = L' := by
  intro n
  induction n with
  | zero =>
    intro L L' hn _ _ hc' _ _ e
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL
    exact (eq_nil_of_flatten hc' (by rw [← e]; rfl)).symm
  | succ n ih =>
    intro L L' hn hc hs hc' hs' hnd e
    cases L with
    | nil => exact (eq_nil_of_flatten hc' (by rw [← e]; rfl)).symm
    | cons c0 L0 =>
    cases L' with
    | nil => exact eq_nil_of_flatten hc e
    | cons c0' L0' =>
    obtain ⟨B, R, eL, hBne, hsp, hB, hBpw, hRs, hRc, hRlen⟩ := decomp hc hs
    obtain ⟨B', R', eL', hBne', hsp', hB', hBpw', hRs', hRc', -⟩ := decomp hc' hs'
    rw [← e] at hsp'
    obtain ⟨hpp, hnn⟩ := split_unique hsp hsp'
    have hw : (c0 :: L0).flatten = B.flatten ++ R.flatten := by rw [eL, List.flatten_append]
    have hw' : (c0' :: L0').flatten = B'.flatten ++ R'.flatten := by rw [eL', List.flatten_append]
    obtain ⟨hBB, hRR⟩ := List.append_inj (hw.symm.trans (e.trans hw')) hnn
    have hnd' : (B.flatten.map Prod.snd).Nodup ∧ (R.flatten.map Prod.snd).Nodup := by
      rw [hw, List.map_append, List.nodup_append] at hnd; exact ⟨hnd.1, hnd.2.1⟩
    -- the first blocks: both are the cycles of the first face, by Lemma 3(i)
    have hsl := slope_flatten (f := f) hBne fun c hc => ⟨ne_nil_of_pcan (hB c hc).1, (hB c hc).2⟩
    set g := adj f B.flatten
    have hcanB : ∀ c ∈ B, Canon Prod.snd g c := fun c hc =>
      (canon_adj_iff Prod.snd (ne_nil_of_pcan (hB c hc).1) hsl.1 ((hB c hc).2.trans hsl.2.symm) c).1 (hB c hc).1.2
    have hcanB' : ∀ c ∈ B', Canon Prod.snd g c := fun c hc =>
      (canon_adj_iff Prod.snd (ne_nil_of_pcan (hB' c hc).1) hsl.1
        ((hB' c hc).2.trans (hpp.symm.trans hsl.2.symm)) c).1 (hB' c hc).1.2
    have h1 := unsort_of_canon hcanB hBpw hnd'.1
    have h2 := unsort_of_canon hcanB' hBpw' (by rw [← hBB]; exact hnd'.1)
    have hBeq : B = B' := by rw [← h1, ← h2, hBB]
    have hReq : R = R' := ih R R' (by simp only [List.length_cons] at hn hRlen; omega) hRc hRs hRc' hRs' hnd'.2 hRR
    rw [eL, eL', hBeq, hReq]

/-- **Every word with positive partial increments and distinct labels is a sorted concatenation of cycles.** -/
theorem exists_sorted : ∀ (n : ℕ) (w : List (A × ℕ)), w.length ≤ n → Pos f w → (w.map Prod.snd).Nodup →
    ∃ L, (∀ c ∈ L, PCan f c) ∧ Sorted f L ∧ L.flatten = w := by
  intro n
  induction n with
  | zero =>
    intro w hn _ _
    exact ⟨[], by simp, List.Pairwise.nil, by simp [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]⟩
  | succ n ih =>
    intro w hn hpos hnd
    rcases List.eq_nil_or_concat' w with rfl | hwne
    · exact ⟨[], by simp, List.Pairwise.nil, rfl⟩
    have hw : w ≠ [] := by obtain ⟨L, b, rfl⟩ := hwne; simp
    obtain ⟨p, m, hsp⟩ := exists_split (f := f) hw
    obtain ⟨hm0, hmw, hA, hinc, hS⟩ := hsp
    set u := w.take m with hu
    set v := w.drop m with hv
    have hlu : u.length = m := by rw [hu, List.length_take, min_eq_left hmw]
    have hune : u ≠ [] := by intro h; rw [h] at hlu; simp at hlu; omega
    have hp : 0 < p := by
      have h1 : (0 : ℚ) < inc f u := by exact_mod_cast hpos m hm0 hmw
      rw [hinc] at h1
      by_contra hle; rw [not_lt] at hle
      have : p * (m : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
      linarith
    -- the first face is balanced for its adjusted increments
    have hAu : Above f p u := fun i => by
      have := hA (min i m)
      rwa [← List.take_take] at this
    have hincu : (inc f u : ℚ) = p * u.length := by rw [hlu]; exact hinc
    have hbal : Bal (adj f u) u := by
      refine ⟨fun i => ?_, by rw [inc_adj]; ring⟩
      rw [inc_adj]
      have h1 := hAu i
      have : (0 : ℚ) ≤ (u.length : ℚ) * inc f (u.take i) - (inc f u : ℚ) * (u.take i).length := by
        rw [hincu]; have := len_pos hune; nlinarith
      exact_mod_cast this
    have hndu : (u.map Prod.snd).Nodup := hnd.sublist ((List.take_sublist _ _).map _)
    have hndv : (v.map Prod.snd).Nodup := hnd.sublist ((List.drop_sublist _ _).map _)
    obtain ⟨hflatB, hcanB, hpwB⟩ := cycles_gen hndu hbal
    set B := unsortWord (f := adj f u) Prod.snd u
    have hslu : slope f u = p := by
      rw [slope, hincu, mul_div_assoc, div_self (len_pos hune).ne', mul_one]
    have hBc : ∀ c ∈ B, PCan f c ∧ slope f c = p := by
      intro c hc
      obtain ⟨hcan, hcne⟩ := hcanB c hc
      have h0 := hcan.choose_spec.1.2
      rw [inc_adj] at h0
      have hsl : slope f c = slope f u := (slope_eq_iff hcne hune).2 (by linarith)
      refine ⟨⟨?_, (canon_adj_iff Prod.snd hcne hune hsl c).2 hcan⟩, hsl.trans hslu⟩
      have := inc_eq_slope_mul (f := f) hcne
      rw [hsl, hslu] at this
      have : (0 : ℚ) < inc f c := by rw [this]; exact mul_pos hp (len_pos hcne)
      exact_mod_cast this
    -- the rest has positive partial increments, and slopes above `p`
    have hposv : Pos f v := fun j hj hjv => by
      have := hS j hj hjv
      have : (0 : ℚ) < inc f (v.take j) := lt_of_le_of_lt (by positivity) this
      exact_mod_cast this
    have hlv : v.length ≤ n := by rw [hv, List.length_drop]; omega
    obtain ⟨R, hRc, hRs, hRflat⟩ := ih v hlv hposv hndv
    have hRsl : ∀ d ∈ R, p < slope f d := by
      intro d hd
      cases R with
      | nil => simp at hd
      | cons d0 R0 =>
        obtain ⟨B', -, -, -, hsp', -⟩ := decomp hRc hRs
        rw [hRflat] at hsp'
        have hpd0 : p < slope f d0 := by
          have h1 := hS _ hsp'.1 hsp'.2.1
          rw [hsp'.2.2.2.1] at h1
          exact lt_of_mul_lt_mul_right h1 (by positivity)
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hpd0
        · exact lt_of_lt_of_le hpd0 (slope_le_of_srel ((List.pairwise_cons.1 hRs).1 d hd))
    refine ⟨B ++ R, fun c hc => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact (hBc c hc).1
      · exact hRc c hc
    · rw [Sorted, List.pairwise_append]
      refine ⟨hpwB.imp_of_mem fun {c d} hc hd h => Or.inr ⟨by rw [(hBc c hc).2, (hBc d hd).2], h⟩, hRs,
        fun c hc d hd => Or.inl (by rw [(hBc c hc).2]; exact hRsl d hd)⟩
    · rw [List.flatten_append, hflatB, hRflat, List.take_append_drop]

end Slit236
