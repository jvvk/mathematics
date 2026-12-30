import Mathlib

/-!
# Metric cops and robber: finite and inequality cores

Companion to the note "Weak and strong cop numbers of metric graphs" (Mohar's Problems 1 and 3,
numbered as in arXiv 2205.11633v1; published in Canad. J. Math. 77 (2025)). The continuous game (agility,
strategies, infinite plays) is NOT formalised here; the paper proves it. This file certifies the finite combinatorics and the
inequalities those proofs rest on.

1. `two_stationary_cops`: on at most eight points with any symmetric distance `d`, there are two
   points `p, q` such that every walk that never stays and never immediately reverses has a step
   `v → u` blocked by `p` or `q`, where `p` blocks `v → u` when `u = p` or `d p u ≤ d v u`. This is
   the combinatorial core of `c₀(X(Kₙ, w)) ≤ 3` for `n ≤ 8` (shortest-edge selection, the
   involution argument, and the four-pairs case).
2. `k7_certificate`: the escape certificate, equation (3) of the paper, for the weighting of `K₇`
   by cyclic distance (ranks 0, 2, 1), checked over all 42 ordered pairs.
3. `safe_via_p`, `safe_via_j_far`, `unsafe_j_only_if`, `second_cop_exit`: the error-margin
   inequalities of the escape argument.
4. `guard_near_a`, `guard_near_b`, `shadow_lipschitz`: one cop guarding a pair of points.
5. `star_motion_lipschitz`, `star_motion_reaches`, `star_motion_inside`: the changing-star motion
   of the lifting lemma for commensurable lengths.
-/

namespace MetricCops

open Finset

/-! ## 1. Shortest-edge selection with a strict tie-break -/

section Selection

variable {n : ℕ}

/-- Index of the unordered pair `{u, v}`, used to break ties between equal distances. -/
def edgeIdx (u v : Fin n) : ℕ := n * min u.val v.val + max u.val v.val

lemma edgeIdx_comm (u v : Fin n) : edgeIdx u v = edgeIdx v u := by
  simp [edgeIdx, min_comm, max_comm]

lemma edgeIdx_inj {u v v' : Fin n} (h : edgeIdx u v = edgeIdx u v') : v = v' := by
  have hb : max u.val v.val < n := max_lt u.isLt v.isLt
  have hb' : max u.val v'.val < n := max_lt u.isLt v'.isLt
  unfold edgeIdx at h
  have h1 := congrArg (· % n) h
  have h2 := congrArg (· / n) h
  have hn : 0 < n := u.pos
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at h1
  have e1 : (n * min u.val v.val + max u.val v.val) / n = min u.val v.val := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hb, add_zero]
  have e2 : (n * min u.val v'.val + max u.val v'.val) / n = min u.val v'.val := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hb', add_zero]
  simp only [e1, e2] at h2
  have s1 := min_add_max u.val v.val
  have s2 := min_add_max u.val v'.val
  exact Fin.ext (by omega)

variable (d : Fin n → Fin n → ℝ)

/-- Distance, then the pair index: a strict total order on the edges at a vertex. -/
def key (u v : Fin n) : ℝ ×ₗ ℕ := toLex (d u v, edgeIdx u v)

lemma key_comm (hd : ∀ u v, d u v = d v u) (u v : Fin n) : key d u v = key d v u := by
  simp [key, hd u v, edgeIdx_comm]

lemma key_inj {u v v' : Fin n} (h : key d u v = key d u v') : v = v' := by
  have := congrArg (fun z => (ofLex z).2) h
  exact edgeIdx_inj (by simpa [key] using this)

lemma dist_le_of_key_le {u v v' : Fin n} (h : key d u v ≤ key d u v') : d u v ≤ d u v' := by
  rcases (Prod.Lex.le_iff).1 h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

/-- The vertex of `S` other than `u` nearest to `u` (least key); `u` itself if there is none. -/
noncomputable def sel (S : Finset (Fin n)) (u : Fin n) : Fin n :=
  if h : (S.erase u).Nonempty then Classical.choose ((S.erase u).exists_min_image (key d u) h)
  else u

variable {d}

lemma sel_spec {S : Finset (Fin n)} {u : Fin n} (h : (S.erase u).Nonempty) :
    sel d S u ∈ S ∧ sel d S u ≠ u ∧ ∀ v ∈ S, v ≠ u → key d u (sel d S u) ≤ key d u v := by
  have hs := Classical.choose_spec ((S.erase u).exists_min_image (key d u) h)
  simp only [sel, h, dite_true]
  refine ⟨(mem_erase.1 hs.1).2, (mem_erase.1 hs.1).1, fun v hv hvu => hs.2 v ?_⟩
  exact mem_erase.2 ⟨hvu, hv⟩

/-- `p` blocks the traversal `v → u` when it sits on `u` or is no farther from `u` than `v` is. -/
def Blocks (d : Fin n → Fin n → ℝ) (p v u : Fin n) : Prop := u = p ∨ d p u ≤ d v u

/-- Vertices a stationary cop at `p` excludes as destinations from within `S`. -/
noncomputable def excl (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (p : Fin n) :
    Finset (Fin n) :=
  insert p (S.filter fun u => sel d S u = p)

lemma blocks_of_mem_excl (hd : ∀ u v, d u v = d v u) {S : Finset (Fin n)} {p u v : Fin n}
    (hu : u ∈ excl d S p) (hv : v ∈ S) (hvu : v ≠ u) : Blocks d p v u := by
  rcases mem_insert.1 hu with h | h
  · exact Or.inl h
  · right
    obtain ⟨huS, hsel⟩ := mem_filter.1 h
    have hne : (S.erase u).Nonempty := ⟨v, mem_erase.2 ⟨hvu, hv⟩⟩
    have := dist_le_of_key_le d ((sel_spec hne).2.2 v hv hvu)
    rw [hsel] at this
    rw [hd p u, hd v u]
    exact this

/-- With no vertex selected twice, selection is an involution (the strict tie-break excludes
longer cycles). -/
lemma sel_involutive (hd : ∀ u v, d u v = d v u) {S : Finset (Fin n)} (hS : 2 ≤ S.card)
    (hinj : Set.InjOn (sel d S) S) : ∀ u ∈ S, sel d S (sel d S u) = u := by
  have hne : ∀ u ∈ S, (S.erase u).Nonempty := fun u hu => by
    rw [← card_pos, card_erase_of_mem hu]; omega
  have hmem : ∀ u ∈ S, sel d S u ∈ S := fun u hu => (sel_spec (d := d) (hne u hu)).1
  by_contra hcon
  push Not at hcon
  set X := S.filter fun x => sel d S (sel d S x) ≠ x with hX
  have hXne : X.Nonempty := by
    obtain ⟨u, hu, h⟩ := hcon
    exact ⟨u, mem_filter.2 ⟨hu, h⟩⟩
  obtain ⟨u, huX, hmin⟩ := X.exists_min_image (fun x => key d x (sel d S x)) hXne
  obtain ⟨huS, hu2⟩ := mem_filter.1 huX
  set v := sel d S u
  have hvS : v ∈ S := hmem u huS
  have hvX : v ∈ X := by
    refine mem_filter.2 ⟨hvS, fun h => hu2 ?_⟩
    exact hinj (hmem _ (hmem _ huS)) huS h
  have hvu : u ≠ v := (sel_spec (d := d) (hne u huS)).2.1.symm
  have hle := (sel_spec (d := d) (hne v hvS)).2.2 u huS hvu
  have hneq : key d v (sel d S v) ≠ key d v u := fun h => hu2 (key_inj d h)
  have hlt : key d v (sel d S v) < key d u v := by
    rw [key_comm d hd u v]; exact lt_of_le_of_ne hle hneq
  exact absurd (hmin v hvX) (not_le.2 hlt)

/-- A fixed-point-free involution of a finset has even cardinality. -/
lemma even_card_of_involution {S : Finset (Fin n)} (σ : Fin n → Fin n)
    (hmem : ∀ u ∈ S, σ u ∈ S) (hinv : ∀ u ∈ S, σ (σ u) = u) (hfp : ∀ u ∈ S, σ u ≠ u) :
    Even S.card := by
  set P := S.filter fun x => x < σ x
  have hdisj : Disjoint P (P.image σ) := by
    rw [disjoint_left]
    intro x hxP hxI
    obtain ⟨y, hyP, rfl⟩ := mem_image.1 hxI
    obtain ⟨hyS, hy⟩ := mem_filter.1 hyP
    have hx := (mem_filter.1 hxP).2
    rw [hinv y hyS] at hx
    exact lt_asymm hy hx
  have hcover : S = P ∪ P.image σ := by
    ext x
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hfp x hx).symm with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · refine mem_union_right _ (mem_image.2 ⟨σ x, mem_filter.2 ⟨hmem x hx, ?_⟩, hinv x hx⟩)
        rw [hinv x hx]; exact h
    · intro hx
      rcases mem_union.1 hx with h | h
      · exact (mem_filter.1 h).1
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        exact hmem y (mem_filter.1 hy).1
  have hcard : (P.image σ).card = P.card := by
    refine card_image_of_injOn fun a ha b hb hab => ?_
    have := congrArg σ hab
    rwa [hinv a (mem_filter.1 ha).1, hinv b (mem_filter.1 hb).1] at this
  rw [hcover, card_union_of_disjoint hdisj, hcard]
  exact ⟨P.card, rfl⟩

/-- Either some stationary cop excludes three vertices of `S`, or selection on `S` is a
fixed-point-free involution and `|S|` is even. -/
lemma excl_dichotomy (hd : ∀ u v, d u v = d v u) {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    (∃ p ∈ S, 3 ≤ (excl d S p ∩ S).card) ∨
      ((∀ u ∈ S, sel d S (sel d S u) = u) ∧ Even S.card) := by
  have hne : ∀ u ∈ S, (S.erase u).Nonempty := fun u hu => by
    rw [← card_pos, card_erase_of_mem hu]; omega
  by_cases hinj : Set.InjOn (sel d S) S
  · right
    have hinv := sel_involutive hd hS hinj
    refine ⟨hinv, even_card_of_involution (sel d S) (fun u hu => (sel_spec (d := d) (hne u hu)).1) hinv
      (fun u hu => (sel_spec (d := d) (hne u hu)).2.1)⟩
  · left
    simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨a, ha, b, hb, hab, hne'⟩ := hinj
    refine ⟨sel d S a, (sel_spec (d := d) (hne a ha)).1, ?_⟩
    have h3 : ({sel d S a, a, b} : Finset (Fin n)) ⊆ excl d S (sel d S a) ∩ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_inter.2 ⟨mem_insert_self _ _, (sel_spec (d := d) (hne a ha)).1⟩
      · exact mem_inter.2 ⟨mem_insert_of_mem (mem_filter.2 ⟨ha, rfl⟩), ha⟩
      · exact mem_inter.2 ⟨mem_insert_of_mem (mem_filter.2 ⟨hb, hab.symm⟩), hb⟩
    have hsa : sel d S a ≠ a := (sel_spec (d := d) (hne a ha)).2.1
    have hsb : sel d S a ≠ b := by rw [hab]; exact (sel_spec (d := d) (hne b hb)).2.1
    have : ({sel d S a, a, b} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hsa, hsb]), card_pair hne']
    exact this ▸ card_le_card h3

/-- One stationary cop leaves at most two vertices of a set of at most five. -/
lemma one_cop (hd : ∀ u v, d u v = d v u) (hn : 0 < n) {S : Finset (Fin n)} (hS : S.card ≤ 5) :
    ∃ p, (S \ excl d S p).card ≤ 2 := by
  by_cases h2 : S.card ≤ 2
  · exact ⟨⟨0, hn⟩, (card_le_card sdiff_subset).trans h2⟩
  push Not at h2
  have hne : ∀ u ∈ S, (S.erase u).Nonempty := fun u hu => by
    rw [← card_pos, card_erase_of_mem hu]; omega
  rcases excl_dichotomy hd (by omega : 2 ≤ S.card) with ⟨p, _, hp⟩ | ⟨hinv, hev⟩
  · refine ⟨p, ?_⟩
    have := card_sdiff_add_card_inter S (excl d S p)
    rw [inter_comm] at this; omega
  · obtain ⟨u, hu⟩ : S.Nonempty := by rw [← card_pos]; omega
    refine ⟨u, ?_⟩
    have hsu := (sel_spec (d := d) (hne u hu)).2.1
    have h2' : ({u, sel d S u} : Finset (Fin n)) ⊆ S ∩ excl d S u := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨hu, mem_insert_self _ _⟩
      · exact mem_inter.2 ⟨(sel_spec (d := d) (hne u hu)).1,
          mem_insert_of_mem (mem_filter.2 ⟨(sel_spec (d := d) (hne u hu)).1, hinv u hu⟩)⟩
    have hc := card_le_card h2'
    rw [card_pair hsu.symm] at hc
    have := card_sdiff_add_card_inter S (excl d S u)
    have h4 : S.card ≠ 3 ∧ S.card ≠ 5 := by
      constructor <;> intro h <;> rw [h] at hev <;> exact absurd hev (by decide)
    omega

end Selection

/-! ## 2. Walks that never stay and never reverse -/

section Walks

variable {n : ℕ} {d : Fin n → Fin n → ℝ}

/-- No step is blocked by `p` or `q`. -/
def Unblocked (d : Fin n → Fin n → ℝ) (p q : Fin n) (w : ℕ → Fin n) : Prop :=
  ∀ i, ¬ Blocks d p (w i) (w (i + 1)) ∧ ¬ Blocks d q (w i) (w (i + 1))

lemma three_distinct {w : ℕ → Fin n} (hs : ∀ i, w (i + 1) ≠ w i) (hr : ∀ i, w (i + 2) ≠ w i)
    (i : ℕ) : ({w i, w (i + 1), w (i + 2)} : Finset (Fin n)).card = 3 := by
  rw [card_insert_of_notMem, card_pair (hs (i + 1)).symm]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨(hs i).symm, (hr i).symm⟩

lemma no_three_in {w : ℕ → Fin n} (hs : ∀ i, w (i + 1) ≠ w i) (hr : ∀ i, w (i + 2) ≠ w i)
    {T : Finset (Fin n)} (hT : T.card ≤ 2) (i : ℕ) :
    ¬ (w i ∈ T ∧ w (i + 1) ∈ T ∧ w (i + 2) ∈ T) := by
  rintro ⟨h0, h1, h2⟩
  have hsub : ({w i, w (i + 1), w (i + 2)} : Finset (Fin n)) ⊆ T := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [three_distinct hs hr] at this; omega

/-- Two exclusion steps leaving at most two vertices block every walk. -/
lemma blocked_of_two_steps (hd : ∀ u v, d u v = d v u) {p q : Fin n}
    (hT : ((univ \ excl d univ p) \ excl d (univ \ excl d univ p) q).card ≤ 2)
    {w : ℕ → Fin n} (hs : ∀ i, w (i + 1) ≠ w i) (hr : ∀ i, w (i + 2) ≠ w i) :
    ¬ Unblocked d p q w := by
  intro hu
  set S1 := univ \ excl d univ p
  have h1 : ∀ i, w (i + 1) ∈ S1 := fun i => by
    refine mem_sdiff.2 ⟨mem_univ _, fun h => (hu i).1 ?_⟩
    exact blocks_of_mem_excl hd h (mem_univ _) (hs i).symm
  have h2 : ∀ i, w (i + 2) ∈ S1 \ excl d S1 q := fun i =>
    mem_sdiff.2 ⟨h1 (i + 1), fun h => (hu (i + 1)).2
      (blocks_of_mem_excl hd h (h1 i) (hs (i + 1)).symm)⟩
  exact no_three_in hs hr hT 2 ⟨h2 0, h2 1, h2 2⟩

/-- The eight-vertex case with four mutual nearest pairs. -/
lemma four_pairs (hd : ∀ u v, d u v = d v u) (hn : n = 8)
    (hinv : ∀ u, sel d univ (sel d univ u) = u) :
    ∃ p q : Fin n, ∀ w : ℕ → Fin n, (∀ i, w (i + 1) ≠ w i) → (∀ i, w (i + 2) ≠ w i) →
      ¬ Unblocked d p q w := by
  subst hn
  set σ := sel d (univ : Finset (Fin 8))
  have hne : ∀ u : Fin 8, ((univ : Finset (Fin 8)).erase u).Nonempty := fun u => by
    rw [← card_pos, card_erase_of_mem (mem_univ u)]; simp
  have hfp : ∀ u, σ u ≠ u := fun u => (sel_spec (d := d) (hne u)).2.1
  set x : Fin 8 := 0
  set y := σ x
  set B : Finset (Fin 8) := {x, y}
  have hBc : (univ \ B).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair (hfp x).symm]; omega
  obtain ⟨p, hpB, hpmin⟩ := (univ \ B).exists_min_image (fun z => d z x) hBc
  set A : Finset (Fin 8) := {p, σ p}
  have hpx : p ≠ x := fun h => (mem_sdiff.1 hpB).2 (by simp [B, h])
  have hpy : p ≠ y := fun h => (mem_sdiff.1 hpB).2 (by simp [B, h])
  have hspx : σ p ≠ x := fun h => hpy (by rw [← hinv p, h])
  have hspy : σ p ≠ y := fun h => hpx (by rw [← hinv p, h, hinv x])
  have hABc : (univ \ (B ∪ A)).Nonempty := by
    have hBA : Disjoint B A := by
      simp [B, A, disjoint_left, hpx.symm, hpy.symm, hspx.symm, hspy.symm]
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hBA, card_pair (hfp x).symm, card_pair (hfp p).symm]; omega
  obtain ⟨q, hqBA, hqmin⟩ := (univ \ (B ∪ A)).exists_min_image (fun z => d z y) hABc
  have hqnot : q ∉ B ∪ A := (mem_sdiff.1 hqBA).2
  have hqx : q ≠ x := fun h => hqnot (by simp [B, h])
  have hqy : q ≠ y := fun h => hqnot (by simp [B, h])
  have hqp : q ≠ p := fun h => hqnot (by simp [A, h])
  have hqsp : q ≠ σ p := fun h => hqnot (by simp [A, h])
  have hsqx : σ q ≠ x := fun h => hqy (by rw [← hinv q, h])
  have hsqy : σ q ≠ y := fun h => hqx (by rw [← hinv q, h, hinv x])
  have hsqp : σ q ≠ p := fun h => hqsp (by rw [← hinv q, h])
  have hsqsp : σ q ≠ σ p := fun h => hqp (by rw [← hinv q, h, hinv p])
  -- `D` is what remains: exactly two vertices.
  set D : Finset (Fin 8) := univ \ ({x, y, p, σ p, q, σ q} : Finset (Fin 8))
  have hDc : D.card ≤ 2 := by
    have h6 : ({x, y, p, σ p, q, σ q} : Finset (Fin 8)).card = 6 := by
      have hxy : x ≠ y := (hfp x).symm
      have hpsp : p ≠ σ p := (hfp p).symm
      have hqsq : q ≠ σ q := (hfp q).symm
      have h1 : x ∉ ({y, p, σ p, q, σ q} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hxy, hpx.symm, hspx.symm, hqx.symm, hsqx.symm⟩
      have h2 : y ∉ ({p, σ p, q, σ q} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hpy.symm, hspy.symm, hqy.symm, hsqy.symm⟩
      have h3 : p ∉ ({σ p, q, σ q} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hpsp, hqp.symm, hsqp.symm⟩
      have h4 : σ p ∉ ({q, σ q} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hqsp.symm, hsqsp.symm⟩
      rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
        card_insert_of_notMem h4, card_pair hqsq]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h6]
  refine ⟨p, q, fun w hs hr hu => ?_⟩
  -- After the first step the walk avoids `A` and `C`.
  have hA : ∀ i, w (i + 1) ≠ p ∧ w (i + 1) ≠ σ p := fun i => by
    have hmemA : ∀ u, (u = p ∨ u = σ p) → u ∈ excl d univ p := fun u hu' => by
      rcases hu' with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hinv p⟩)
    exact ⟨fun h => (hu i).1 (blocks_of_mem_excl hd (hmemA _ (Or.inl h)) (mem_univ _)
      (hs i).symm), fun h => (hu i).1 (blocks_of_mem_excl hd (hmemA _ (Or.inr h)) (mem_univ _)
      (hs i).symm)⟩
  have hC : ∀ i, w (i + 1) ≠ q ∧ w (i + 1) ≠ σ q := fun i => by
    have hmemC : ∀ u, (u = q ∨ u = σ q) → u ∈ excl d univ q := fun u hu' => by
      rcases hu' with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hinv q⟩)
    exact ⟨fun h => (hu i).2 (blocks_of_mem_excl hd (hmemC _ (Or.inl h)) (mem_univ _)
      (hs i).symm), fun h => (hu i).2 (blocks_of_mem_excl hd (hmemC _ (Or.inr h)) (mem_univ _)
      (hs i).symm)⟩
  -- From `D` the walk cannot enter `B`.
  have hstay : ∀ i, w (i + 1) ∈ D → w (i + 2) ∈ D := fun i hD => by
    have hD' := (mem_sdiff.1 hD).2
    simp only [mem_insert, mem_singleton, not_or] at hD'
    obtain ⟨hdx, hdy, hdp, hdsp, _, _⟩ := hD'
    refine mem_sdiff.2 ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => (hu (i + 1)).1 (Or.inr ?_), fun h => (hu (i + 1)).2 (Or.inr ?_),
      (hA (i + 1)).1, (hA (i + 1)).2, (hC (i + 1)).1, (hC (i + 1)).2⟩
    · rw [h]
      exact hpmin _ (mem_sdiff.2 ⟨mem_univ _, by simp [B, hdx, hdy]⟩)
    · rw [h]
      exact hqmin _ (mem_sdiff.2 ⟨mem_univ _, by simp [B, A, hdx, hdy, hdp, hdsp]⟩)
  have hBD : ∀ i, w (i + 1) ∈ B ∨ w (i + 1) ∈ D := fun i => by
    by_cases hB : w (i + 1) ∈ B
    · exact Or.inl hB
    · right
      refine mem_sdiff.2 ⟨mem_univ _, ?_⟩
      simp only [B, mem_insert, mem_singleton, not_or] at hB
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hB.1, hB.2, (hA i).1, (hA i).2, (hC i).1, (hC i).2⟩
  have hBc2 : B.card ≤ 2 := card_le_two
  rcases hBD 0 with h1 | h1
  · rcases hBD 1 with h2 | h2
    · rcases hBD 2 with h3 | h3
      · exact no_three_in hs hr hBc2 1 ⟨h1, h2, h3⟩
      · exact no_three_in hs hr hDc 3 ⟨h3, hstay 2 h3, hstay 3 (hstay 2 h3)⟩
    · exact no_three_in hs hr hDc 2 ⟨h2, hstay 1 h2, hstay 2 (hstay 1 h2)⟩
  · exact no_three_in hs hr hDc 1 ⟨h1, hstay 0 h1, hstay 1 (hstay 0 h1)⟩

/-- **Two stationary cops on at most eight points.** For any symmetric distance on `n ≤ 8`
points there are `p, q` blocking some step of every walk that never stays and never immediately
reverses. -/
theorem two_stationary_cops (hd : ∀ u v, d u v = d v u) (hn0 : 0 < n) (hn : n ≤ 8) :
    ∃ p q : Fin n, ∀ w : ℕ → Fin n, (∀ i, w (i + 1) ≠ w i) → (∀ i, w (i + 2) ≠ w i) →
      ¬ Unblocked d p q w := by
  by_cases h2 : n ≤ 2
  · refine ⟨⟨0, hn0⟩, ⟨0, hn0⟩, fun w hs hr _ => ?_⟩
    have : (univ : Finset (Fin n)).card ≤ 2 := by simpa using h2
    exact no_three_in hs hr this 0 ⟨mem_univ _, mem_univ _, mem_univ _⟩
  push Not at h2
  have hU : 2 ≤ (univ : Finset (Fin n)).card := by simp; omega
  have hcardU : (univ : Finset (Fin n)).card = n := by simp
  rcases excl_dichotomy hd hU with ⟨p, _, hp⟩ | ⟨hinv, hev⟩
  · -- some vertex is selected twice: one cop leaves at most five
    have hS1 : (univ \ excl d univ p).card ≤ 5 := by
      have := card_sdiff_add_card_inter (univ : Finset (Fin n)) (excl d univ p)
      rw [inter_comm] at this; omega
    obtain ⟨q, hq⟩ := one_cop hd hn0 hS1
    exact ⟨p, q, fun w hs hr => blocked_of_two_steps hd hq hs hr⟩
  · by_cases h8 : n = 8
    · exact four_pairs hd h8 (fun u => hinv u (mem_univ u))
    · -- an involution on an even number of points below eight: at most six points
      have h6 : n ≤ 6 := by
        rw [hcardU] at hev
        rcases hev with ⟨k, hk⟩; omega
      have hne : ∀ u : Fin n, ((univ : Finset (Fin n)).erase u).Nonempty := fun u => by
        rw [← card_pos, card_erase_of_mem (mem_univ u)]; simp; omega
      set p : Fin n := ⟨0, hn0⟩
      have hsp := (sel_spec (d := d) (hne p)).2.1
      have h2' : ({p, sel d univ p} : Finset (Fin n)) ⊆ univ ∩ excl d univ p := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.2 ⟨mem_univ _, mem_insert_self _ _⟩
        · exact mem_inter.2 ⟨mem_univ _,
            mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hinv _ (mem_univ _)⟩)⟩
      have hc := card_le_card h2'
      rw [card_pair hsp.symm] at hc
      have hS1 : (univ \ excl d univ p).card ≤ 5 := by
        have := card_sdiff_add_card_inter (univ : Finset (Fin n)) (excl d univ p)
        omega
      obtain ⟨q, hq⟩ := one_cop hd hn0 hS1
      exact ⟨p, q, fun w hs hr => blocked_of_two_steps hd hq hs hr⟩

end Walks

/-! ## 3. The escape certificate on `K₇` -/

section Certificate

/-- Rank of the pair `{i, j}` in `ℤ/7`: cyclic distances 1, 2, 3 get ranks 0, 2, 1. -/
def rank7 (i j : Fin 7) : ℤ :=
  let k := min ((i.val + 7 - j.val) % 7) ((j.val + 7 - i.val) % 7)
  if k = 1 then 0 else if k = 2 then 2 else 1

/-- Gap `g_u = r(p,u) - r(v,u)`. -/
def gap (v p u : Fin 7) : ℤ := rank7 p u - rank7 v u

/-- Exits of `v` other than `p` (every pair has rank below 3, so every pair is an exit). -/
def exitsOther (v p : Fin 7) : Finset (Fin 7) := (univ.erase v).erase p

/-- Condition (3) of the paper: two positive gaps, and each positive gap pairs positively with two others. -/
def Cert (v p : Fin 7) : Prop :=
  2 ≤ ((exitsOther v p).filter fun u => 0 < gap v p u).card ∧
    ∀ u ∈ exitsOther v p, 0 < gap v p u →
      2 ≤ (((exitsOther v p).erase u).filter fun w => 0 < gap v p w + gap v p u).card

instance (v p : Fin 7) : Decidable (Cert v p) := by unfold Cert; infer_instance

/-- **The `K₇` certificate**: condition (3) holds for all 42 ordered pairs of distinct vertices.
A finite check of the table the paper prints (three rows up to symmetry). -/
theorem k7_certificate : ∀ v p : Fin 7, v ≠ p → Cert v p := by decide

/-- Every vertex has six exits, at least the four the argument needs. -/
theorem k7_exits (v : Fin 7) : 4 ≤ (univ.erase v).card := by decide +revert

end Certificate

/-! ## 4. Margins in the escape argument

Lengths are `A + r + e` with `A ≥ 100`, integer ranks `0 ≤ r ≤ R ≤ 5` and `|e| < 1/10`; the robber
keeps separation `η = 1/10` on clock `h = 1/10`, so the timing slack `e₀ + η` is at most `1/5`. -/

section Margins

/-- Via the cop's nearer endpoint `p`: a positive integer gap makes the exit safe. -/
theorem safe_via_p {A x rp rv ep ev s : ℝ} (hx : 0 ≤ x) (hgap : 1 ≤ rp - rv)
    (hep : -(1/10) < ep) (hev : ev < 1/10) (hs : s ≤ 1/5) :
    (A + rv + ev) + s ≤ x + (A + rp + ep) := by linarith

/-- The same with the gap made positive only together with the cop's offset `x`. -/
theorem safe_via_p' {A x rp rv ep ev s : ℝ} (hgx : 2/5 ≤ (rp - rv) + x)
    (hep : -(1/10) < ep) (hev : ev < 1/10) (hs : s ≤ 1/5) :
    (A + rv + ev) + s ≤ x + (A + rp + ep) := by linarith

/-- Via the far endpoint `j` to an exit other than `j`: at least `3(A - 1/10)/2`, which beats any
exit length plus slack. -/
theorem safe_via_j_far {A rv ev s : ℝ} (hA : 100 ≤ A) (hr : rv ≤ 5) (hev : ev < 1/10)
    (hs : s ≤ 1/5) : (A + rv + ev) + s ≤ 3 * (A - 1/10) / 2 := by linarith

/-- The exit `j` itself is unsafe only if the offset exceeds `g_j - 2/5`. -/
theorem unsafe_j_only_if {A x rp rv ep ev s : ℝ} (hep : -(1/10) < ep) (hev : ev < 1/10)
    (hs : s ≤ 1/5) (hx : x ≤ (rp - rv) - 2/5) :
    (A + rv + ev) + s ≤ (A + rp + ep) - x := by linarith

/-- In the bad case `x > g_j - 2/5`, an exit `w` with `g_w + g_j ≥ 1` (integers) is safe via `p`. -/
theorem second_cop_exit {gj gw : ℤ} {xr : ℝ} (hsum : 0 < gw + gj)
    (hx : (gj : ℝ) - 2/5 < xr) : (2/5 : ℝ) ≤ gw + xr := by
  have : (1 : ℝ) ≤ gw + gj := by exact_mod_cast hsum
  linarith

/-- An edge is a shortest route: two edges between distinct vertices cost more than one. -/
theorem edge_is_shortest {A : ℝ} (hA : 100 ≤ A) (R : ℝ) (hR : R ≤ 5) :
    A + R + 1/10 < 2 * (A - 1/10) := by linarith

end Margins

/-! ## 5. Guarding a pair, and the changing-star motion -/

section Guard

variable {α : Type*} [PseudoMetricSpace α]

/-- The shadow coordinate `min(D, d(a,r))` is 1-Lipschitz in the robber's position. -/
theorem shadow_lipschitz (a : α) (D : ℝ) (r r' : α) :
    |min D (dist a r) - min D (dist a r')| ≤ dist r r' := by
  have h : |dist a r - dist a r'| ≤ dist r r' := by
    simpa [dist_comm a r, dist_comm a r'] using abs_dist_sub_le r r' a
  have : |min D (dist a r) - min D (dist a r')| ≤ |dist a r - dist a r'| := by
    simpa using abs_min_sub_min_le_max D (dist a r) D (dist a r')
  exact this.trans h

/-- A cop at shadow coordinate on a shortest `a`-`b` arc is no farther from `a` than the robber. -/
theorem guard_near_a {a r c : α} {D : ℝ} (hca : dist c a = min D (dist a r)) :
    dist c a ≤ dist a r := hca ▸ min_le_right _ _

/-- ... and no farther from `b`. -/
theorem guard_near_b {a b r c : α} (hcb : dist c b = dist a b - min (dist a b) (dist a r)) :
    dist c b ≤ dist r b := by
  rw [hcb]
  rcases le_total (dist a b) (dist a r) with h | h
  · rw [min_eq_left h, sub_self]; exact dist_nonneg
  · rw [min_eq_right h]; linarith [dist_triangle a r b]

end Guard

section Star

/-- The coordinate `min(t - d, L t)` of the changing-star motion is 1-Lipschitz when `L` is. -/
theorem star_motion_lipschitz {L : ℝ → ℝ} (hL : LipschitzWith 1 L) (d : ℝ) :
    LipschitzWith 1 (fun t => min (t - d) (L t)) := by
  have h1 : LipschitzWith 1 (fun t : ℝ => t - d) :=
    LipschitzWith.of_dist_le_mul fun s t => by simp [Real.dist_eq]
  simpa using h1.min hL

/-- It stays within the allowed radius. -/
theorem star_motion_inside (L : ℝ → ℝ) (d t : ℝ) : min (t - d) (L t) ≤ L t := min_le_right _ _

/-- It reaches the tip by time 6 if the centre is reached by time 3 and the radius is at most 3. -/
theorem star_motion_reaches {L : ℝ → ℝ} {d t : ℝ} (hd : d ≤ 3) (hL : L t ≤ 3) (ht : 6 ≤ t) :
    min (t - d) (L t) = L t := min_eq_right (by linarith)

end Star

end MetricCops
