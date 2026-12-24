-- Copyright (c) 2026 Vít Plánočka. MIT license, see NOTICE.md.
import SawBound.Defs

/-!
# Layer 2 — unique factorisation of bridges into irreducible bridges

The deliverable of this file is

* `flatten_isBridge` : a nonempty list of irreducible bridges concatenates to a bridge;
* `flatten_injective` : the concatenation map is injective on lists of irreducible bridges;

and the counting consequence

* `card_factSet_le_b` : `#{factorisations of total length n} ≤ b n`.

Everything is stated for `List Step`; the translation to the `Walk n = Fin n → Step`
counts of `Defs.lean` happens only in the final section.
-/

namespace SawBound

/-! ## 1. Path algebra

`path` is a `List.scanl`; this section records the translation ("shift") behaviour that
concatenation of walks induces on the vertex list.
-/

/-- The transition function used by `path`: apply one step to a lattice point. -/
def stepAt (p : ℤ × ℤ) (s : Step) : ℤ × ℤ := (p.1 + s.delta.1, p.2 + s.delta.2)

theorem path_def (w : List Step) : path w = List.scanl stepAt (0, 0) w := rfl

/-- The endpoint of a walk, as a lattice point. -/
def endPt (w : List Step) : ℤ × ℤ := List.foldl stepAt (0, 0) w

@[simp] theorem endPt_nil : endPt [] = (0, 0) := rfl

theorem path_ne_nil (w : List Step) : path w ≠ [] := by
  rw [path_def]; exact List.scanl_ne_nil

theorem getLast_path (w : List Step) (h : path w ≠ []) : (path w).getLast h = endPt w :=
  List.getLast_scanl h

theorem endX_eq_endPt (w : List Step) : endX w = (endPt w).1 :=
  congrArg Prod.fst (getLast_path w _)

theorem zero_pair_add (t : ℤ × ℤ) : ((0 : ℤ), (0 : ℤ)) + t = t := by
  rw [Prod.ext_iff]; constructor <;> simp

/-- One step commutes with translation. -/
theorem stepAt_add (p t : ℤ × ℤ) (s : Step) : stepAt (p + t) s = stepAt p s + t := by
  rw [Prod.ext_iff]
  constructor <;> simp [stepAt] <;> ring

theorem scanl_stepAt_shift (b t : ℤ × ℤ) (l : List Step) :
    List.scanl stepAt (b + t) l = (List.scanl stepAt b l).map (· + t) := by
  induction l generalizing b with
  | nil => simp
  | cons s l ih => simp [stepAt_add, ih]

theorem scanl_stepAt_start (t : ℤ × ℤ) (l : List Step) :
    List.scanl stepAt t l = (List.scanl stepAt (0, 0) l).map (· + t) := by
  have h := scanl_stepAt_shift (0, 0) t l
  rwa [zero_pair_add] at h

theorem foldl_stepAt_shift (b t : ℤ × ℤ) (l : List Step) :
    List.foldl stepAt (b + t) l = List.foldl stepAt b l + t := by
  induction l generalizing b with
  | nil => simp
  | cons s l ih => simp [stepAt_add, ih]

theorem foldl_stepAt_start (t : ℤ × ℤ) (l : List Step) :
    List.foldl stepAt t l = List.foldl stepAt (0, 0) l + t := by
  have h := foldl_stepAt_shift (0, 0) t l
  rwa [zero_pair_add] at h

/-- **Translation lemma.**  The vertices of a concatenation are the vertices of the first
factor followed by the vertices of the second, translated by the endpoint of the first. -/
theorem path_append (u v : List Step) :
    path (u ++ v) = path u ++ (path v).tail.map (· + endPt u) := by
  rw [path_def, path_def, path_def, List.scanl_append]
  have hkey : List.scanl stepAt (List.foldl stepAt (0, 0) u) v
      = (List.scanl stepAt (0, 0) v).map (· + endPt u) := by
    rw [show List.foldl stepAt (0, 0) u = endPt u from rfl, scanl_stepAt_start]
  rw [hkey]
  congr 1
  simp

theorem path_tail_append (u v : List Step) :
    (path (u ++ v)).tail = (path u).tail ++ (path v).tail.map (· + endPt u) := by
  obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (path_ne_nil u)
  rw [path_append, hx]
  simp

theorem endPt_append (u v : List Step) : endPt (u ++ v) = endPt u + endPt v := by
  simp only [endPt, List.foldl_append]
  rw [foldl_stepAt_start (List.foldl stepAt (0, 0) u) v]
  exact add_comm _ _

theorem endX_append (u v : List Step) : endX (u ++ v) = endX u + endX v := by
  simp [endX_eq_endPt, endPt_append]

/-- Splitting a walk at position `i`, on the level of vertex lists. -/
theorem path_tail_split (u : List Step) (i : ℕ) :
    (path u).tail
      = (path (u.take i)).tail ++ (path (u.drop i)).tail.map (· + endPt (u.take i)) := by
  conv_lhs => rw [← List.take_append_drop i u]
  exact path_tail_append _ _

theorem endX_split (u : List Step) (i : ℕ) :
    endX u = endX (u.take i) + endX (u.drop i) := by
  conv_lhs => rw [← List.take_append_drop i u]
  exact endX_append _ _

/-! ## 2. Bridges under concatenation and restriction -/

theorem mem_path_iff {p : ℤ × ℤ} {w : List Step} :
    p ∈ path w ↔ p = (0, 0) ∨ p ∈ (path w).tail := by
  cases w with
  | nil => simp [path]
  | cons s l => simp [path_def]

theorem endPt_mem_path_tail {w : List Step} (h : w ≠ []) : endPt w ∈ (path w).tail := by
  obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil h
  have h1 : (path (s :: l)).tail = List.scanl stepAt (stepAt (0, 0) s) l := by
    simp [path_def]
  have h2 : endPt (s :: l) = List.foldl stepAt (stepAt (0, 0) s) l := rfl
  rw [h1, h2, ← List.getLast_scanl (List.scanl_ne_nil)]
  exact List.getLast_mem _

/-- A bridge ends strictly to the right of the origin. -/
theorem endX_pos {w : List Step} (hw : IsBridge w) : 0 < endX w := by
  have h := hw.2.2 (endPt w) (endPt_mem_path_tail hw.1)
  rw [endX_eq_endPt]
  exact h.1

theorem fst_le_endX_of_mem_path {w : List Step} (hw : IsBridge w) {p : ℤ × ℤ}
    (hp : p ∈ path w) : p.1 ≤ endX w := by
  rcases mem_path_iff.mp hp with rfl | h
  · exact le_of_lt (endX_pos hw)
  · exact (hw.2.2 p h).2

/-- **Concatenation of bridges is a bridge.** -/
theorem isBridge_append {u v : List Step} (hu : IsBridge u) (hv : IsBridge v) :
    IsBridge (u ++ v) := by
  have hxu : 0 < endX u := endX_pos hu
  have hxv : 0 < endX v := endX_pos hv
  have hx : endX (u ++ v) = endX u + endX v := endX_append u v
  have hinj : Function.Injective (fun p : ℤ × ℤ => p + endPt u) := fun x y h => by
    simpa using h
  refine ⟨by simp [hu.1], ?_, ?_⟩
  · rw [IsSAW, path_append, List.nodup_append]
    refine ⟨hu.2.1, List.Nodup.map hinj (List.Nodup.sublist (List.tail_sublist _) hv.2.1), ?_⟩
    intro x hx1 y hy
    obtain ⟨r, hr, hrx⟩ := List.mem_map.mp hy
    have h1 : x.1 ≤ endX u := fst_le_endX_of_mem_path hu hx1
    have h2 : 0 < r.1 := (hv.2.2 r hr).1
    have h3 : y.1 = r.1 + endX u := by rw [← hrx]; simp [endX_eq_endPt]
    intro hEq
    rw [hEq] at h1
    omega
  · intro p hp
    rw [path_tail_append] at hp
    rcases List.mem_append.mp hp with h | h
    · have h1 := hu.2.2 p h
      rw [hx]
      omega
    · obtain ⟨r, hr, hrx⟩ := List.mem_map.mp h
      have h1 := hv.2.2 r hr
      have h3 : p.1 = r.1 + endX u := by rw [← hrx]; simp [endX_eq_endPt]
      rw [hx]
      omega

/-- **Restriction lemma.**  If `p ++ q` is a bridge and the vertices of `p` do not overshoot
`endX p`, then `p` itself is a bridge.  (Positivity of the `x`-coordinates is inherited from
`p ++ q`; only the upper bound has to be supplied — and it is *not* automatic, see
`Validate`-style counterexample `p = [E,E,N,W,N]`, `q = [E,E]` in the report.) -/
theorem isBridge_of_append_left {p q : List Step} (hpq : IsBridge (p ++ q)) (hp : p ≠ [])
    (hub : ∀ r ∈ (path p).tail, r.1 ≤ endX p) : IsBridge p := by
  refine ⟨hp, ?_, ?_⟩
  · have h := hpq.2.1
    rw [IsSAW, path_append, List.nodup_append] at h
    exact h.1
  · intro r hr
    refine ⟨?_, hub r hr⟩
    have hmem : r ∈ (path (p ++ q)).tail := by
      rw [path_tail_append]; exact List.mem_append_left _ hr
    exact (hpq.2.2 r hmem).1

/-- Every suffix of a bridge satisfies the *upper* half of the bridge condition. -/
theorem drop_upper {u : List Step} (hu : IsBridge u) (i : ℕ) :
    ∀ r ∈ (path (u.drop i)).tail, r.1 ≤ endX (u.drop i) := by
  intro r hr
  have hmem : r + endPt (u.take i) ∈ (path u).tail := by
    rw [path_tail_split u i]
    exact List.mem_append_right _ (List.mem_map_of_mem hr)
  have h1 := (hu.2.2 _ hmem).2
  have h2 : (r + endPt (u.take i)).1 = r.1 + endX (u.take i) := by
    simp [endX_eq_endPt]
  have h3 : endX u = endX (u.take i) + endX (u.drop i) := endX_split u i
  omega

/-! ## 3. Renewal levels (cuts) -/

/-- `i` is a **renewal level** of `w`: an interior position at which `w` splits into two
bridges. -/
def IsCut (w : List Step) (i : ℕ) : Prop :=
  0 < i ∧ i < w.length ∧ IsBridge (w.take i) ∧ IsBridge (w.drop i)

instance (w : List Step) (i : ℕ) : Decidable (IsCut w i) := by unfold IsCut; infer_instance

theorem isIrredBridge_iff {w : List Step} :
    IsIrredBridge w ↔ IsBridge w ∧ ∀ i, ¬ IsCut w i := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    rintro i ⟨h0, hlt, ht, hd⟩
    exact h ⟨i, hlt⟩ h0 ⟨ht, hd⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    rintro ⟨i, hi⟩ h0 hsplit
    exact h i ⟨h0, hi, hsplit.1, hsplit.2⟩

theorem not_isCut_of_irred {w : List Step} (h : IsIrredBridge w) (i : ℕ) : ¬ IsCut w i :=
  (isIrredBridge_iff.mp h).2 i

/-- The junction point of a concatenation is a renewal level. -/
theorem isCut_append {u q : List Step} (hu : IsBridge u) (hq : IsBridge q) :
    IsCut (u ++ q) u.length := by
  refine ⟨List.length_pos_of_ne_nil hu.1, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    have := List.length_pos_of_ne_nil hq.1
    omega
  · rw [List.take_left]; exact hu
  · rw [List.drop_left]; exact hq

/-- **Key lemma.**  Prefixing an *irreducible* bridge kills every renewal level strictly
below the junction: `u ++ q` has no cut at any `i < u.length`.  Note that no hypothesis at
all is needed on `q`. -/
theorem not_isCut_lt_of_irred {u : List Step} (hu : IsIrredBridge u) (q : List Step)
    {i : ℕ} (hlt : i < u.length) : ¬ IsCut (u ++ q) i := by
  rintro ⟨h0, _, ht, hd⟩
  rw [List.take_append_of_le_length (le_of_lt hlt)] at ht
  rw [List.drop_append_of_le_length (le_of_lt hlt)] at hd
  have hne : u.drop i ≠ [] := by
    rw [Ne, List.drop_eq_nil_iff]; omega
  have hdrop : IsBridge (u.drop i) :=
    isBridge_of_append_left hd hne (drop_upper hu.1 i)
  exact not_isCut_of_irred hu i ⟨h0, hlt, ht, hdrop⟩

/-! ## 4. Unique factorisation -/

/-- A *factorisation*: a list of irreducible bridges. -/
def IsIrredList (F : List (List Step)) : Prop := ∀ u ∈ F, IsIrredBridge u

instance (F : List (List Step)) : Decidable (IsIrredList F) := by
  unfold IsIrredList; infer_instance

theorem IsIrredList.tail {u : List Step} {F : List (List Step)}
    (h : IsIrredList (u :: F)) : IsIrredList F := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem IsIrredList.head {u : List Step} {F : List (List Step)}
    (h : IsIrredList (u :: F)) : IsIrredBridge u := h u (List.mem_cons_self ..)

theorem flatten_ne_nil {F : List (List Step)} (hF : IsIrredList F) (h : F ≠ []) :
    F.flatten ≠ [] := by
  obtain ⟨u, F', rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [List.flatten_cons, Ne, List.append_eq_nil_iff, not_and]
  intro hu
  exact absurd hu hF.head.1.1

/-- **A factorisation concatenates to a bridge.** -/
theorem flatten_isBridge : ∀ {F : List (List Step)}, IsIrredList F → F ≠ [] →
    IsBridge F.flatten := by
  intro F
  induction F with
  | nil => intro _ h; exact absurd rfl h
  | cons u F' ih =>
    intro hF _
    have hu : IsBridge u := hF.head.1
    rcases eq_or_ne F' [] with rfl | h
    · simpa using hu
    · have hF' : IsBridge F'.flatten := ih hF.tail h
      simpa using isBridge_append hu hF'

/-- Auxiliary half of the "first block has the same length" argument. -/
theorem head_length_not_lt {u v : List Step} {F' G' : List (List Step)}
    (hu : IsIrredBridge u) (hv : IsIrredBridge v) (hF' : IsIrredList F')
    (h : u ++ F'.flatten = v ++ G'.flatten) : ¬ (u.length < v.length) := by
  intro hlt
  -- `F'` cannot be empty: otherwise `u` is the whole word, which is at least as long as `v`.
  have hF'ne : F' ≠ [] := by
    rintro rfl
    have : u.length = v.length + G'.flatten.length := by
      have := congrArg List.length h
      simpa using this
    omega
  have hbF' : IsBridge F'.flatten := flatten_isBridge hF' hF'ne
  have hcut : IsCut (u ++ F'.flatten) u.length := isCut_append hu.1 hbF'
  rw [h] at hcut
  exact not_isCut_lt_of_irred hv _ hlt hcut

theorem head_length_eq {u v : List Step} {F' G' : List (List Step)}
    (hu : IsIrredBridge u) (hv : IsIrredBridge v)
    (hF' : IsIrredList F') (hG' : IsIrredList G')
    (h : u ++ F'.flatten = v ++ G'.flatten) : u.length = v.length := by
  have h1 := head_length_not_lt hu hv hF' h
  have h2 := head_length_not_lt hv hu hG' h.symm
  omega

/-- **Unique factorisation (injectivity form).**  A word has at most one factorisation into
irreducible bridges. -/
theorem flatten_injective : ∀ {F G : List (List Step)}, IsIrredList F → IsIrredList G →
    F.flatten = G.flatten → F = G := by
  intro F
  induction F with
  | nil =>
    intro G _ hG h
    rcases eq_or_ne G [] with rfl | hne
    · rfl
    · exact absurd (by simpa using h.symm) (flatten_ne_nil hG hne)
  | cons u F' ih =>
    intro G hF hG h
    rcases eq_or_ne G [] with rfl | hne
    · exact absurd (by simpa using h) (flatten_ne_nil hF (by simp))
    · obtain ⟨v, G', rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.flatten_cons] at h
      have hlen : u.length = v.length :=
        head_length_eq hF.head hG.head hF.tail hG.tail h
      have huv : u = v := by
        have := congrArg (fun l => List.take u.length l) h
        simpa [hlen, List.take_left, List.take_left' hlen.symm] using this
      subst huv
      have hrest : F'.flatten = G'.flatten := by
        have := congrArg (fun l => List.drop u.length l) h
        simpa [List.drop_left] using this
      rw [ih hF.tail hG.tail hrest]

/-! ## 5. Counting

The Layer-0 counts `a`, `b` live on `Walk n = Fin n → Step`.  This section moves them to
`Finset (List Step)`, where the injection of §4 can be applied directly, and packages the
result as the renewal inequality Layer 3 needs.
-/

/-- All step lists of length `n`, as a `Finset`. -/
def listsOfLen (n : ℕ) : Finset (List Step) :=
  (Finset.univ : Finset (Walk n)).image toList

theorem toList_injective {n : ℕ} : Function.Injective (toList : Walk n → List Step) :=
  List.ofFn_injective

theorem mem_listsOfLen {n : ℕ} {w : List Step} : w ∈ listsOfLen n ↔ w.length = n := by
  simp only [listsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp [toList]
  · rintro rfl
    exact ⟨fun i => w[i], by simp [toList]⟩

theorem card_listsOfLen_filter (n : ℕ) (p : List Step → Prop) [DecidablePred p] :
    ((listsOfLen n).filter p).card = Fintype.card {f : Walk n // p (toList f)} := by
  rw [listsOfLen, Finset.filter_image, Finset.card_image_of_injective _ toList_injective,
    Fintype.card_subtype]

/-- `n`-step bridges, as a `Finset` of step lists. -/
def bridgeSet (n : ℕ) : Finset (List Step) := (listsOfLen n).filter IsBridge

/-- `n`-step irreducible bridges, as a `Finset` of step lists. -/
def irredSet (n : ℕ) : Finset (List Step) := (listsOfLen n).filter IsIrredBridge

theorem card_bridgeSet (n : ℕ) : (bridgeSet n).card = b n :=
  card_listsOfLen_filter n IsBridge

theorem card_irredSet (n : ℕ) : (irredSet n).card = a n :=
  card_listsOfLen_filter n IsIrredBridge

theorem mem_irredSet {n : ℕ} {u : List Step} :
    u ∈ irredSet n ↔ u.length = n ∧ IsIrredBridge u := by
  simp [irredSet, Finset.mem_filter, mem_listsOfLen]

/-- All factorisations (lists of irreducible bridges) of total length `n`. -/
def factSet : ℕ → Finset (List (List Step))
  | 0 => {[]}
  | (n + 1) => (Finset.range (n + 1)).biUnion fun j =>
      (irredSet (j + 1)).biUnion fun u => (factSet (n - j)).image (fun G => u :: G)
  termination_by n => n
  decreasing_by omega

theorem sum_length_pos {F : List (List Step)} (hF : IsIrredList F) (h : F ≠ []) :
    0 < (F.map List.length).sum := by
  obtain ⟨u, F', rfl⟩ := List.exists_cons_of_ne_nil h
  have hu : 0 < u.length := List.length_pos_of_ne_nil hF.head.1.1
  simp only [List.map_cons, List.sum_cons]
  omega

theorem mem_factSet : ∀ {n : ℕ} {F : List (List Step)},
    F ∈ factSet n ↔ IsIrredList F ∧ (F.map List.length).sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      intro F
      rw [factSet]
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by intro u hu; simp at hu, by simp⟩
      · rintro ⟨h1, h2⟩
        by_contra hne
        have := sum_length_pos h1 hne
        omega
    | (m + 1) =>
      intro F
      rw [factSet]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, u, hu, G, hG, rfl⟩
        rw [mem_irredSet] at hu
        rw [ih (m - j) (by omega)] at hG
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hu.2
          · exact hG.1 x hx
        · simp only [List.map_cons, List.sum_cons, hu.1, hG.2]
          omega
      · rintro ⟨h1, h2⟩
        have hne : F ≠ [] := by
          rintro rfl; simp at h2
        obtain ⟨u, G, rfl⟩ := List.exists_cons_of_ne_nil hne
        have hu : IsIrredBridge u := h1.head
        have hulen : 0 < u.length := List.length_pos_of_ne_nil hu.1.1
        simp only [List.map_cons, List.sum_cons] at h2
        refine ⟨u.length - 1, by omega, u, mem_irredSet.mpr ⟨by omega, hu⟩,
          G, ?_, rfl⟩
        rw [ih (m - (u.length - 1)) (by omega)]
        exact ⟨h1.tail, by omega⟩

/-- **The counting inequality.**  Distinct factorisations concatenate to distinct bridges,
so there are at most `b n` factorisations of total length `n`. -/
theorem card_factSet_le_b (n : ℕ) (hn : 0 < n) : (factSet n).card ≤ b n := by
  rw [← card_bridgeSet]
  refine Finset.card_le_card_of_injOn List.flatten ?_ ?_
  · intro F hF
    rw [Finset.mem_coe, mem_factSet] at hF
    have hne : F ≠ [] := by rintro rfl; simp at hF; omega
    rw [Finset.mem_coe, bridgeSet, Finset.mem_filter, mem_listsOfLen]
    exact ⟨by rw [List.length_flatten, hF.2], flatten_isBridge hF.1 hne⟩
  · intro F hF G hG h
    rw [Finset.mem_coe, mem_factSet] at hF hG
    exact flatten_injective hF.1 hG.1 h

/-- **The renewal recursion** for the number of factorisations. -/
theorem card_factSet_succ (n : ℕ) :
    (factSet (n + 1)).card
      = ∑ j ∈ Finset.range (n + 1), a (j + 1) * (factSet (n - j)).card := by
  rw [factSet]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.card_biUnion]
    · have hconst : ∀ u ∈ irredSet (j + 1),
          ((factSet (n - j)).image (fun G => u :: G)).card = (factSet (n - j)).card := by
        intro u _
        exact Finset.card_image_of_injective _ (fun G H h => by simpa using h)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_irredSet]
    · intro u _ v _ huv
      simp only [Finset.disjoint_left, Finset.mem_image]
      rintro F ⟨G, _, rfl⟩ ⟨H, _, hH⟩
      exact huv (by injection hH with h1 _; exact h1.symm)
  · intro j _ k _ hjk
    simp only [Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
    rintro F ⟨u, hu, G, hG, rfl⟩ ⟨v, hv, H, hH, hEq⟩
    rw [mem_irredSet] at hu hv
    injection hEq with h1 _
    have e1 := hu.1
    have e2 := hv.1
    rw [h1] at e2
    exact hjk (by omega)

/-- The number of factorisations of total length `n`.  This is `[xⁿ] ∑_{k≥0} A(x)^k`, the
quantity Layer 3 compares against `b n`. -/
def facts (n : ℕ) : ℕ := (factSet n).card

theorem facts_zero : facts 0 = 1 := by
  rw [facts, factSet]; simp

theorem facts_succ (n : ℕ) :
    facts (n + 1) = ∑ j ∈ Finset.range (n + 1), a (j + 1) * facts (n - j) :=
  card_factSet_succ n

theorem facts_le_b (n : ℕ) (hn : 0 < n) : facts n ≤ b n := card_factSet_le_b n hn

/-! ### The `k`-tuple form

The task statement asks for the map on `k`-tuples for each fixed `k`.  A `k`-tuple of
irreducible bridges with total length `n` is the same thing as an element of `factSet n` of
list-length `k`, so the `k`-graded statement is a filter of the above. -/

theorem length_le_sum_map_length {F : List (List Step)} (hF : IsIrredList F) :
    F.length ≤ (F.map List.length).sum := by
  induction F with
  | nil => simp
  | cons u F' ih =>
    have hu : 0 < u.length := List.length_pos_of_ne_nil hF.head.1.1
    have h := ih hF.tail
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem factSet_length_le {n : ℕ} {F : List (List Step)} (hF : F ∈ factSet n) : F.length ≤ n := by
  rw [mem_factSet] at hF
  have := length_le_sum_map_length hF.1
  omega

/-- `k`-tuples of irreducible bridges with total length `n`. -/
def factSetOfLen (n k : ℕ) : Finset (List (List Step)) :=
  (factSet n).filter (fun F => F.length = k)

theorem mem_factSetOfLen {n k : ℕ} {F : List (List Step)} :
    F ∈ factSetOfLen n k ↔ IsIrredList F ∧ F.length = k ∧ (F.map List.length).sum = n := by
  simp only [factSetOfLen, Finset.mem_filter, mem_factSet]
  tauto

/-- For each fixed `k`, the number of `k`-tuples of irreducible bridges of total length `n`
is at most `b n`. -/
theorem card_factSetOfLen_le_b (n k : ℕ) (hn : 0 < n) : (factSetOfLen n k).card ≤ b n :=
  le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (card_factSet_le_b n hn)

theorem sum_card_factSetOfLen (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (factSetOfLen n k).card = facts n :=
  (Finset.card_eq_sum_card_fiberwise
    (fun _ hF => Finset.mem_range.mpr (Nat.lt_succ_of_le (factSet_length_le hF)))).symm

/-- **The counting inequality in the form Layer 3 uses**: summing over the number of
irreducible factors still stays below the bridge count. -/
theorem sum_card_factSetOfLen_le_b (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), (factSetOfLen n k).card ≤ b n := by
  rw [sum_card_factSetOfLen]; exact facts_le_b n hn

/-! ## 6. The Layer-3 interface

Layer 3 works with an *undercount* `ã ≤ a`.  What it needs from Layer 2 is that the renewal
transform of `ã` — i.e. `[xⁿ] ∑_{k≥0} Ã(x)^k` — is still bounded by `b n`.  That is
`renewal_le_b` below, which is the whole of Layer 2 packaged as one arithmetic statement. -/

/-- The renewal transform of a coefficient sequence `f`: `renewal f n = [xⁿ] 1/(1 - F(x))`
for `F(x) = ∑_{m≥1} f m xᵐ`, i.e. `∑_{k≥0} [xⁿ] F(x)^k`. -/
def renewal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | (n + 1) => ∑ j ∈ Finset.range (n + 1), f (j + 1) * renewal f (n - j)
  termination_by n => n
  decreasing_by omega

theorem renewal_a : ∀ n, renewal a n = facts n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [renewal, facts_zero]
    | (m + 1) =>
      rw [renewal, facts_succ]
      exact Finset.sum_congr rfl (fun j _ => by rw [ih (m - j) (by omega)])

theorem renewal_mono {f g : ℕ → ℕ} (h : ∀ m, f m ≤ g m) : ∀ n, renewal f n ≤ renewal g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [renewal, renewal]
    | (m + 1) =>
      rw [renewal, renewal]
      exact Finset.sum_le_sum
        (fun j _ => Nat.mul_le_mul (h (j + 1)) (ih (m - j) (by omega)))

/-- **Layer 2, packaged for Layer 3.**  If `ã` undercounts irreducible bridges, then the
number of `ã`-weighted factorisations of length `n` is at most the number of `n`-step
bridges. -/
theorem renewal_le_b {f : ℕ → ℕ} (h : ∀ m, f m ≤ a m) (n : ℕ) (hn : 0 < n) :
    renewal f n ≤ b n :=
  ((renewal_mono h n).trans (renewal_a n).le).trans (facts_le_b n hn)

end SawBound
