import LeanProofs.WilfInvolution.RS

/-!
# Wilf's identity, Section 2: open arcs of an involution

An involution `g` of `{0, …, r-1}` (as a function on `ℕ`). Read the labels downwards; just before label `j` is
read, the *open word* `W g r j` lists the left endpoints `g b < j` of the arcs whose right end `b ≥ j` has been read,
in decreasing order of `b`. `T j = P (W j)` is the tableau of Section 2:

* `g j = j`: `T j = T (j+1)`;
* `g j < j`: `T j = ins (T (j+1)) (g j)`;
* `g j > j`: `T j = del j (T (j+1))` (restriction property).

Increasing subsequences of the open word are nestings of open arcs (`IS_W_iff`), and Lemma 1 relates nestings to
decreasing subsequences (`DS_iff`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution
namespace Enc

open Classical RS

/-- An involution of `{0, …, r-1}`. -/
def Inv (g : ℕ → ℕ) (r : ℕ) : Prop := ∀ i < r, g i < r ∧ g (g i) = i

/-- The right endpoints `b ≥ j` with left end below `j`, in decreasing order. -/
def Bl (g : ℕ → ℕ) (r j : ℕ) : List ℕ := (List.range r).reverse.filter fun b => decide (j ≤ b ∧ g b < j)

/-- **The open word.** -/
def W (g : ℕ → ℕ) (r j : ℕ) : List ℕ := (Bl g r j).map g

lemma mem_Bl (g : ℕ → ℕ) (r j b : ℕ) : b ∈ Bl g r j ↔ b < r ∧ j ≤ b ∧ g b < j := by
  simp [Bl]

lemma Bl_pairwise (g : ℕ → ℕ) (r j : ℕ) : (Bl g r j).Pairwise (· > ·) := by
  unfold Bl
  exact (List.pairwise_reverse.2 List.pairwise_lt_range).sublist List.filter_sublist

lemma mem_W {g : ℕ → ℕ} {r j : ℕ} (a : ℕ) : a ∈ W g r j ↔ ∃ b, b < r ∧ j ≤ b ∧ g b < j ∧ g b = a := by
  simp only [W, List.mem_map, mem_Bl]
  constructor
  · rintro ⟨b, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨b, h1, h2, h3, rfl⟩
  · rintro ⟨b, h1, h2, h3, rfl⟩; exact ⟨b, ⟨h1, h2, h3⟩, rfl⟩

lemma W_lt {g : ℕ → ℕ} {r j a : ℕ} (h : a ∈ W g r j) : a < j := by
  obtain ⟨b, -, -, h3, rfl⟩ := (mem_W a).1 h; exact h3

lemma W_nodup {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (j : ℕ) : (W g r j).Nodup := by
  unfold W
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    rw [mem_Bl] at hx hy
    have := (hg x hx.1).2; rw [hxy, (hg y hy.1).2] at this; exact this.symm
  · exact (Bl_pairwise g r j).imp (fun h => ne_of_gt h)

lemma mem_W_self {g : ℕ → ℕ} {r j : ℕ} (hg : Inv g r) (hj : j < r) : j ∈ W g r (j + 1) ↔ j < g j := by
  rw [mem_W]
  constructor
  · rintro ⟨b, hb, hjb, hgb, rfl⟩
    have := (hg b hb).2
    by_contra hc; push_neg at hc
    have : g (g b) ≤ g b := by rw [(hg b hb).2]; omega
    rw [(hg b hb).2] at this; omega
  · intro h
    refine ⟨g j, (hg j hj).1, by omega, by rw [(hg j hj).2]; omega, (hg j hj).2⟩

/-- **The open word one step down.** -/
theorem W_step (g : ℕ → ℕ) (r j : ℕ) (hj : j < r) :
    W g r j = (W g r (j + 1)).filter (· < j) ++ (if g j < j then [g j] else []) := by
  -- split the reversed range at `j`
  have hr : (List.range r).reverse = ((List.range (r - j - 1)).map (fun x => j + 1 + x)).reverse ++ [j] ++
      (List.range j).reverse := by
    have : r = (j + 1) + (r - j - 1) := by omega
    conv_lhs => rw [this, List.range_add, List.range_succ]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_singleton, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]
  set M := ((List.range (r - j - 1)).map (fun x => j + 1 + x)).reverse
  have hM : ∀ b ∈ M, j + 1 ≤ b := by intro b hb; simp [M] at hb; obtain ⟨x, -, rfl⟩ := hb; omega
  have hlow : ∀ b ∈ (List.range j).reverse, b < j := by intro b hb; simpa using hb
  unfold W Bl
  rw [hr, List.filter_append, List.filter_append, List.filter_append, List.filter_append]
  have e1 : (List.range j).reverse.filter (fun b => decide (j ≤ b ∧ g b < j)) = [] :=
    List.filter_eq_nil_iff.2 (fun b hb => by have := hlow b hb; simp; omega)
  have e2 : (List.range j).reverse.filter (fun b => decide (j + 1 ≤ b ∧ g b < j + 1)) = [] :=
    List.filter_eq_nil_iff.2 (fun b hb => by have := hlow b hb; simp; omega)
  have e3 : [j].filter (fun b => decide (j + 1 ≤ b ∧ g b < j + 1)) = [] := by simp
  have e4 : M.filter (fun b => decide (j ≤ b ∧ g b < j)) = M.filter (fun b => decide (g b < j)) :=
    List.filter_congr (fun b hb => by have := hM b hb; simp; omega)
  have e5 : M.filter (fun b => decide (j + 1 ≤ b ∧ g b < j + 1)) = M.filter (fun b => decide (g b < j + 1)) :=
    List.filter_congr (fun b hb => by have := hM b hb; simp; omega)
  rw [e1, e2, e3, e4, e5]
  simp only [List.append_nil, List.map_append, List.filter_map]
  rw [List.filter_filter]
  congr 1
  · congr 1; apply List.filter_congr; intro b _; simp; omega
  · by_cases h : g j < j <;> simp [h]

lemma filter_lt_erase {l : List ℕ} (hl : l.Nodup) {j : ℕ} (hle : ∀ a ∈ l, a < j + 1) :
    l.filter (· < j) = l.erase j := by
  rw [hl.erase_eq_filter]; apply List.filter_congr; intro a ha; have := hle a ha
  rcases Nat.lt_or_ge a j with h1 | h1
  · simp [h1, show a ≠ j by omega]
  · have : a = j := by omega
    simp [this]

/-- The tableau of Section 2. -/
noncomputable def T (g : ℕ → ℕ) (r j : ℕ) : Tab := P (W g r j)

lemma T_top (g : ℕ → ℕ) (r : ℕ) : T g r r = [] := by
  have : W g r r = [] := by
    unfold W Bl; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro b hb; simp at hb; simp; omega
  simp [T, this, P]

lemma T_bot (g : ℕ → ℕ) (r : ℕ) : T g r 0 = [] := by
  have : W g r 0 = [] := by
    unfold W Bl; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro b _; simp
  simp [T, this, P]

/-- **The three steps of Section 2.** -/
theorem T_step {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (j : ℕ) (hj : j < r) :
    (g j = j → T g r j = T g r (j + 1)) ∧ (g j < j → T g r j = ins (T g r (j + 1)) (g j)) ∧
      (j < g j → T g r j = del j (T g r (j + 1))) := by
  have hs := W_step g r j hj
  have hnd := W_nodup hg (j + 1)
  have hle : ∀ a ∈ W g r (j + 1), a < j + 1 := fun a ha => W_lt ha
  have hfe := filter_lt_erase hnd hle
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hnot : j ∉ W g r (j + 1) := by rw [mem_W_self hg hj]; omega
    rw [hfe, List.erase_of_not_mem hnot, if_neg (by omega), List.append_nil] at hs
    unfold T; rw [hs]
  · have hnot : j ∉ W g r (j + 1) := by rw [mem_W_self hg hj]; omega
    rw [hfe, List.erase_of_not_mem hnot, if_pos h] at hs
    unfold T; rw [hs, P_snoc]
  · have hin : j ∈ W g r (j + 1) := (mem_W_self hg hj).2 h
    rw [hfe, if_neg (by omega), List.append_nil] at hs
    unfold T; rw [hs]
    exact P_erase_max _ hnd j hin (fun b hb => by have := hle b hb; omega)

/-! ## Nestings and decreasing subsequences (Lemma 1) -/

/-- `L` open arcs at `j`, nested: right ends `b` decreasing, left ends `g b` increasing, `g b < j ≤ b`. -/
def Nest (g : ℕ → ℕ) (r j L : ℕ) : Prop :=
  ∃ l : List ℕ, l.Pairwise (· > ·) ∧ (∀ b ∈ l, b < r ∧ j ≤ b ∧ g b < j) ∧ (l.map g).Pairwise (· < ·) ∧ l.length = L

/-- A decreasing subsequence of length `L`. -/
def DS (g : ℕ → ℕ) (r L : ℕ) : Prop :=
  ∃ s : List ℕ, s.Pairwise (· < ·) ∧ (∀ i ∈ s, i < r) ∧ (s.map g).Pairwise (· > ·) ∧ s.length = L

/-- **Increasing subsequences of the open word are nestings of open arcs.** -/
theorem IS_W_iff (g : ℕ → ℕ) (r j L : ℕ) (hj : j ≤ r) : IS (W g r j) r L ↔ Nest g r j L := by
  constructor
  · rintro ⟨s, hs, hp, -, hl⟩
    obtain ⟨l, hl', rfl⟩ := List.sublist_map_iff.1 hs
    exact ⟨l, (Bl_pairwise g r j).sublist hl', fun b hb => (mem_Bl g r j b).1 (hl'.subset hb), hp,
      by simpa using hl⟩
  · rintro ⟨l, hp, hmem, hpg, hl⟩
    refine ⟨l.map g, ?_, hpg, fun a ha => ?_, by simpa using hl⟩
    · apply List.sublist_map_iff.2
      refine ⟨l, ?_, rfl⟩
      apply List.sublist_of_subperm_of_pairwise _ hp (Bl_pairwise g r j)
      exact List.subperm_of_subset (hp.imp (fun h => ne_of_gt h)) (fun b hb => (mem_Bl g r j b).2 (hmem b hb))
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; have := hmem b hb; omega

lemma pairwise_anti {g : ℕ → ℕ} : ∀ {s : List ℕ}, s.Pairwise (· < ·) → (s.map g).Pairwise (· > ·) →
    ∀ a ∈ s, ∀ b ∈ s, a < b → g b < g a
  | [], _, _, a, ha, _, _, _ => by simp at ha
  | x :: t, h1, h2, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h1
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at h2
    rcases List.mem_cons.1 ha with rfl | ha2
    · rcases List.mem_cons.1 hb with rfl | hb2
      · omega
      · exact h2.1 (g b) ⟨b, hb2, rfl⟩
    · rcases List.mem_cons.1 hb with rfl | hb2
      · have := h1.1 a ha2; omega
      · exact pairwise_anti h1.2 h2.2 a ha2 b hb2 hab

lemma DS_mono {g : ℕ → ℕ} {r L L' : ℕ} (h : DS g r L) (hle : L' ≤ L) : DS g r L' := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  refine ⟨s.take L', h1.sublist (List.take_sublist _ _), fun i hi => h2 i (List.mem_of_mem_take hi), ?_, by simp; omega⟩
  rw [List.map_take]; exact h3.sublist (List.take_sublist _ _)

lemma sup_lt {l : List ℕ} {r : ℕ} (h : ∀ i ∈ l, i < r) (hne : l ≠ []) : l.toFinset.sup id + 1 ≤ r := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
  have : ∃ y ∈ l.toFinset, l.toFinset.sup id = y := by
    obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_eq_sup l.toFinset ⟨x, by simpa using hx⟩ id
    exact ⟨y, hy, hy'⟩
  obtain ⟨y, hy, hy'⟩ := this
  rw [hy']; have := h y (by simpa using hy); omega

lemma le_sup_of_mem {l : List ℕ} {i : ℕ} (h : i ∈ l) : i ≤ l.toFinset.sup id :=
  Finset.le_sup (f := id) (by simpa using h)

lemma pairwise_lt_gt_length {l : List ℕ} (h1 : l.Pairwise (· < ·)) (h2 : l.Pairwise (· > ·)) : l.length ≤ 1 := by
  match l, h1, h2 with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, h1, h2 =>
    have := List.rel_of_pairwise_cons h1 (List.mem_cons_self)
    have := List.rel_of_pairwise_cons h2 (List.mem_cons_self)
    omega

lemma len3 (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    ∀ s : List ℕ, s.length = (s.filter (fun i => decide (p i))).length + (s.filter (fun i => decide (q i))).length +
      (s.filter (fun i => !decide (p i) && !decide (q i))).length ∨ ∃ i ∈ s, p i ∧ q i
  | [] => Or.inl rfl
  | x :: t => by
    rcases len3 p q t with h | ⟨i, hi, h⟩
    · by_cases hp : p x <;> by_cases hq : q x
      · exact Or.inr ⟨x, by simp, hp, hq⟩
      · left; simp [List.filter_cons, hp, hq]; omega
      · left; simp [List.filter_cons, hp, hq]; omega
      · left; simp [List.filter_cons, hp, hq]; omega
    · exact Or.inr ⟨i, by simp [hi], h⟩

/-- **Lemma 1.** An involution has a decreasing subsequence of length `2m+1` iff it has `m+1` nested arcs, or `m`
nested arcs surrounding a fixed point (open at that point). -/
theorem DS_iff {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (m : ℕ) :
    DS g r (2 * m + 1) ↔ (∃ j ≤ r, Nest g r j (m + 1)) ∨ (∃ f < r, g f = f ∧ Nest g r f m) := by
  constructor
  · rintro ⟨s, hs, hr, hd, hl⟩
    have hanti := pairwise_anti hs hd
    have hlen0 : s.length = (s.filter (fun i => decide (i < g i))).length +
        (s.filter (fun i => decide (g i < i))).length + (s.filter (fun i => decide (g i = i))).length := by
      rcases len3 (fun i => i < g i) (fun i => g i < i) s with h | ⟨i, -, h1, h2⟩
      · have hC : s.filter (fun i => !decide (i < g i) && !decide (g i < i)) =
            s.filter (fun i => decide (g i = i)) := List.filter_congr (fun i _ => by
          by_cases h1 : i < g i <;> by_cases h2 : g i < i <;> simp [h1, h2] <;> omega)
        rw [h, hC]
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    have hFx0 : (s.filter (fun i => decide (g i = i))).length ≤ 1 := by
      apply pairwise_lt_gt_length (hs.sublist List.filter_sublist)
      have : (s.filter (fun i => decide (g i = i))).map g = s.filter (fun i => decide (g i = i)) := by
        conv_rhs => rw [← List.map_id (s.filter (fun i => decide (g i = i)))]
        apply List.map_congr_left; intro i hi; simpa using (List.mem_filter.1 hi).2
      rw [← this]; exact hd.sublist (List.filter_sublist.map g)
    set U := s.filter (fun i => decide (i < g i))
    set Dn := s.filter (fun i => decide (g i < i))
    set Fx := s.filter (fun i => decide (g i = i))
    have hlen : s.length = U.length + Dn.length + Fx.length := hlen0
    have hFx : Fx.length ≤ 1 := hFx0
    have hUs : List.Sublist U s := List.filter_sublist
    have hDs : List.Sublist Dn s := List.filter_sublist
    by_cases hU : m + 1 ≤ U.length
    · -- m+1 arcs from the left endpoints
      left
      set U' := U.take (m + 1)
      have hU's : List.Sublist U' s := (List.take_sublist _ _).trans hUs
      have hmemU : ∀ i ∈ U', i ∈ s ∧ i < g i := fun i hi => by
        have := List.mem_of_mem_take hi; simp [U] at this; exact this
      have hne : U' ≠ [] := by
        have hlU : U'.length = m + 1 := by simp [U']; omega
        intro h; rw [h] at hlU; simp at hlU
      refine ⟨U'.toFinset.sup id + 1, sup_lt (fun i hi => hr i (hmemU i hi).1) hne,
        U'.map g, ?_, ?_, ?_, by simp [U']; omega⟩
      · exact hd.sublist (hU's.map g)
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        obtain ⟨his, hig⟩ := hmemU i hi
        refine ⟨(hg i (hr i his)).1, ?_, by rw [(hg i (hr i his)).2]; have := le_sup_of_mem hi; omega⟩
        -- every element of U' lies below g i
        have : ∀ i' ∈ U', i' < g i := by
          intro i' hi'
          obtain ⟨his', hig'⟩ := hmemU i' hi'
          rcases lt_trichotomy i' i with h | h | h
          · omega
          · rw [h]; exact hig
          · have := hanti i his i' his' h; omega
        obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_eq_sup U'.toFinset
          (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil U' hne; exact ⟨x, by simpa using hx⟩) id
        rw [hy']; simp only [id]; have := this y (by simpa using hy); omega
      · have : (U'.map g).map g = U' := by
          rw [List.map_map]; conv_rhs => rw [← List.map_id U']
          apply List.map_congr_left; intro i hi; exact (hg i (hr i (hmemU i hi).1)).2
        rw [this]; exact hs.sublist hU's
    by_cases hD : m + 1 ≤ Dn.length
    · -- m+1 arcs from the right endpoints
      left
      set D' := Dn.take (m + 1)
      have hD's : List.Sublist D' s := (List.take_sublist _ _).trans hDs
      have hmemD : ∀ i ∈ D', i ∈ s ∧ g i < i := fun i hi => by
        have := List.mem_of_mem_take hi; simp [Dn] at this; exact this
      have hne : D'.map g ≠ [] := by
        have hlD : (D'.map g).length = m + 1 := by simp [D']; omega
        intro h; rw [h] at hlD; simp at hlD
      refine ⟨(D'.map g).toFinset.sup id + 1, sup_lt (fun a ha => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; exact (hg i (hr i (hmemD i hi).1)).1) hne,
        D'.reverse, ?_, ?_, ?_, by simp [D']; omega⟩
      · rw [List.pairwise_reverse]; exact hs.sublist hD's
      · intro b hb
        rw [List.mem_reverse] at hb
        obtain ⟨hbs, hgb⟩ := hmemD b hb
        refine ⟨hr b hbs, ?_, by have := le_sup_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩) (l := D'.map g); omega⟩
        have : ∀ a ∈ D'.map g, a < b := by
          intro a ha
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
          obtain ⟨his, hgi⟩ := hmemD i hi
          rcases lt_trichotomy b i with h | h | h
          · have := hanti b hbs i his h; omega
          · rw [← h]; exact hgb
          · omega
        obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_eq_sup (D'.map g).toFinset
          (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne; exact ⟨x, by simpa using hx⟩) id
        rw [hy']; simp only [id]; have := this y (by simpa using hy); omega
      · rw [List.map_reverse, List.pairwise_reverse]; exact hd.sublist (hD's.map g)
    · -- m arcs around the fixed point
      right
      have hUm : U.length = m := by omega
      have hF1 : Fx.length = 1 := by omega
      obtain ⟨f, hf⟩ : ∃ f, Fx = [f] := List.length_eq_one_iff.1 hF1
      have hfmem : f ∈ Fx := by rw [hf]; simp
      have hfs : f ∈ s := (List.mem_filter.1 hfmem).1
      have hff : g f = f := by simpa using (List.mem_filter.1 hfmem).2
      have hmemU : ∀ i ∈ U, i ∈ s ∧ i < g i := fun i hi => by simp [U] at hi; exact hi
      refine ⟨f, hr f hfs, hff, U.map g, hd.sublist (hUs.map g), fun b hb => ?_, ?_, by simp; omega⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        obtain ⟨his, hig⟩ := hmemU i hi
        have hif : i < f := by
          rcases lt_trichotomy i f with h | h | h
          · exact h
          · rw [h, hff] at hig; omega
          · have := hanti f hfs i his h; omega
        have := hanti i his f hfs hif
        refine ⟨(hg i (hr i his)).1, by omega, by rw [(hg i (hr i his)).2]; exact hif⟩
      · have : (U.map g).map g = U := by
          rw [List.map_map]; conv_rhs => rw [← List.map_id U]
          apply List.map_congr_left; intro i hi; exact (hg i (hr i (hmemU i hi).1)).2
        rw [this]; exact hs.sublist hUs
  · rintro (⟨j, hj, l, hp, hmem, hpg, hl⟩ | ⟨f, hf, hff, l, hp, hmem, hpg, hl⟩)
    · apply DS_mono (L := 2 * m + 2) _ (by omega)
      have hgg : (l.map g).map g = l := by
        rw [List.map_map]; conv_rhs => rw [← List.map_id l]
        apply List.map_congr_left; intro b hb; exact (hg b (hmem b hb).1).2
      refine ⟨l.map g ++ l.reverse, ?_, ?_, ?_, by simp; omega⟩
      · rw [List.pairwise_append, List.pairwise_reverse]
        refine ⟨hpg, hp, fun a ha c hc => ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        have := (hmem b hb).2.2; have := (hmem c (List.mem_reverse.1 hc)).2.1; omega
      · intro i hi; rcases List.mem_append.1 hi with hi | hi
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi; exact (hg b (hmem b hb).1).1
        · exact (hmem i (List.mem_reverse.1 hi)).1
      · rw [List.map_append, hgg, List.pairwise_append, List.map_reverse, List.pairwise_reverse]
        refine ⟨hp, hpg, fun a ha c hc => ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hc)
        have := (hmem b hb).2.2; have := (hmem a ha).2.1; omega
    · have hgg : (l.map g).map g = l := by
        rw [List.map_map]; conv_rhs => rw [← List.map_id l]
        apply List.map_congr_left; intro b hb; exact (hg b (hmem b hb).1).2
      have hbf : ∀ b ∈ l, f < b := by
        intro b hb; obtain ⟨h1, h2, h3⟩ := hmem b hb
        rcases lt_or_eq_of_le h2 with h | h
        · exact h
        · rw [← h, hff] at h3; omega
      refine ⟨l.map g ++ [f] ++ l.reverse, ?_, ?_, ?_, by simp; omega⟩
      · rw [List.pairwise_append, List.pairwise_append, List.pairwise_reverse]
        refine ⟨⟨hpg, by simp, fun a ha c hc => ?_⟩, hp, fun a ha c hc => ?_⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; simp at hc; rw [hc]; exact (hmem b hb).2.2
        · have hc' := List.mem_reverse.1 hc
          rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
            have := (hmem b hb).2.2; have := hbf c hc'; omega
          · simp at ha; rw [ha]; exact hbf c hc'
      · intro i hi; simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hi
        rcases hi with (hi | rfl) | hi
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi; exact (hg b (hmem b hb).1).1
        · exact hf
        · exact (hmem i hi).1
      · rw [List.map_append, List.map_append, hgg, List.map_reverse, List.pairwise_append, List.pairwise_append,
          List.pairwise_reverse]
        simp only [List.map_cons, List.map_nil, hff]
        refine ⟨⟨hp, by simp, fun a ha c hc => ?_⟩, hpg, fun a ha c hc => ?_⟩
        · simp at hc; rw [hc]; exact hbf a ha
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hc)
          have h3 := (hmem b hb).2.2
          rcases List.mem_append.1 ha with ha | ha
          · have := (hmem a ha).2.1; omega
          · simp at ha; rw [ha]; exact h3

/-! ## The constraint on the tableaux -/

/-- First row of the tableau at `j`. -/
noncomputable def row0 (g : ℕ → ℕ) (r j : ℕ) : ℕ := ((T g r j).headD ∅).card

lemma nest_iff_row0 {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) {j : ℕ} (hj : j ≤ r) (L : ℕ) :
    Nest g r j L ↔ L ≤ row0 g r j := by
  rw [← IS_W_iff g r j L hj, schensted _ (W_nodup hg j)]
  have : ((P (W g r j)).headD ∅).filter (· < r) = (P (W g r j)).headD ∅ := by
    apply Finset.filter_true_of_mem
    intro z hz
    have hz' : z ∈ ent (P (W g r j)) := by
      cases hP : P (W g r j) with
      | nil => rw [hP] at hz; simp at hz
      | cons A rest => rw [hP] at hz; simp at hz; simp [ent, hz]
    rw [(P_props _ (W_nodup hg j)).2.2] at hz'
    exact lt_of_lt_of_le (W_lt hz') hj
  rw [this]; rfl

/-- **No decreasing subsequence of length `2m+1`** exactly when every first row has at most `m` entries, and fewer
than `m` when a fixed point is read. -/
theorem noDS_iff {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (m : ℕ) :
    ¬ DS g r (2 * m + 1) ↔ ∀ j ≤ r, row0 g r j ≤ m ∧ (j < r → g j = j → row0 g r j < m) := by
  rw [DS_iff hg m]
  constructor
  · intro h j hj
    refine ⟨?_, fun hjr hfix => ?_⟩
    · by_contra hc; push_neg at hc
      exact h (Or.inl ⟨j, hj, (nest_iff_row0 hg hj _).2 hc⟩)
    · by_contra hc; push_neg at hc
      exact h (Or.inr ⟨j, hjr, hfix, (nest_iff_row0 hg hj _).2 hc⟩)
  · rintro h (⟨j, hj, hn⟩ | ⟨f, hf, hff, hn⟩)
    · have := (nest_iff_row0 hg hj _).1 hn; have := (h j hj).1; omega
    · have := (nest_iff_row0 hg hf.le _).1 hn; have := (h f hf.le).2 hf hff; omega

end Enc
end WilfInvolution
