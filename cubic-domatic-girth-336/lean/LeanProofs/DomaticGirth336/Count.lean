/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth336.Measure

/-!
# The dependency count

Working text: `checks/codex-round3/result.md`, Section 1, "Dependency count".

The bad event of window `(s, side)` reads the coordinates `vbl (s, side)`: the coin of `s`, the
phases of `s` and `next s` (`vblF`), and for each of its `W` partners `u` the coordinate deciding
whether `u` offers and the phase of `phaseIdx u` (`vblG`). Another event `(t, side')` shares a
coordinate with it only if

* `t` lies in `Q`: a phase it reads through `vblF` is read here, or its coin is; or
* one of its partners `u'` lies in `Z`: `u'` takes its phase from `s`, `next s` or the phase index
  of a partner `u` of this window, or `u'` is a candidate of the slot of `u` on the other side.
  The event is then determined by `u'` (`g u'`: the slot and side of its mate).

So it has at most `2 |Q| + |Z| ≤ 2 (3 W + 5) + 2 B + W (B + W)` neighbours (`card_nbhd`): `29242`
at `W = 84`, `B = 252`.
-/

@[expose] public section

open Finset TauCeti.Probability

namespace DomaticGirth336

open DomaticGirth

namespace CycleModel

namespace Slots

attribute [local irreducible] W

variable {V : Type*} {P : CycleModel V} {S : Type*} {B : ℕ} (D : Slots P S B)

section Count

variable [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- The coordinates of slot `s` read by its window events. -/
def vblF (s : S) : Finset (S ⊕ S ⊕ V) := {Sum.inr (Sum.inl s), Sum.inl s, Sum.inl (D.next s)}

/-- The coordinates read for the `k`-th partner. -/
def vblG (s : S) (side : Bool) (k : ℕ) : Finset (S ⊕ S ⊕ V) :=
  {D.offCoord (D.partner s side k), Sum.inl (D.phaseIdx (D.partner s side k))}

/-- The coordinates read by the bad event of window `k`. -/
def vbl (k : S × Bool) : Finset (S ⊕ S ⊕ V) :=
  D.vblF k.1 ∪ (range W).biUnion (D.vblG k.1 k.2)

theorem mem_vbl {s : S} {side : Bool} {c : S ⊕ S ⊕ V} :
    c ∈ D.vbl (s, side) ↔ c = Sum.inr (Sum.inl s) ∨ c = Sum.inl s ∨ c = Sum.inl (D.next s) ∨
      ∃ i < W, c = D.offCoord (D.partner s side i) ∨
        c = Sum.inl (D.phaseIdx (D.partner s side i)) := by
  simp only [vbl, vblF, vblG, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton,
    or_assoc]

/-- **Locality.** -/
theorem determined_bad (k : S × Bool) : UniformPi.Determined (D.vbl k : Set (S ⊕ S ⊕ V)) (D.Bad k) := by
  obtain ⟨s, side⟩ := k
  rw [bad_eq]
  intro ω ω' he
  have h : ∀ c, c ∈ D.vbl (s, side) → ω c = ω' c := fun c hc => he c (Finset.mem_coe.2 hc)
  have hf : D.fib s side ω = D.fib s side ω' := by
    simp only [fib, coin, phase, Prod.mk.injEq]
    refine ⟨by rw [h _ (D.mem_vbl.2 (Or.inl rfl))],
      by rw [h _ (D.mem_vbl.2 (Or.inr (Or.inl rfl)))],
      by rw [h _ (D.mem_vbl.2 (Or.inr (Or.inr (Or.inl rfl))))], funext fun i => ?_⟩
    have e1 := h _ (D.mem_vbl.2 (Or.inr (Or.inr (Or.inr ⟨i, i.isLt, Or.inl rfl⟩))))
    have e2 := h _ (D.mem_vbl.2 (Or.inr (Or.inr (Or.inr ⟨i, i.isLt, Or.inr rfl⟩))))
    simp only [partner] at e1 e2
    simp only [hw]
    rw [offer_eq, offer_eq, e1, e2]
  simp only [Set.mem_preimage, hf]

theorem offCoord_inl {u : V} {t : S} (h : D.offCoord u = Sum.inr (Sum.inl t)) :
    D.InCand u ∧ D.slot u = t := by
  unfold offCoord at h; split_ifs at h with hc <;> simp_all

theorem offCoord_inr {u x : V} (h : D.offCoord u = Sum.inr (Sum.inr x)) : u = x := by
  unfold offCoord at h; split_ifs at h with hc <;> simp_all

theorem offCoord_of_inCand {u : V} (h : D.InCand u) :
    D.offCoord u = Sum.inr (Sum.inl (D.slot u)) := by
  unfold offCoord; rw [if_pos h]

theorem offCoord_of_not_inCand {u : V} (h : ¬ D.InCand u) :
    D.offCoord u = Sum.inr (Sum.inr u) := by
  unfold offCoord; rw [if_neg h]

/-- The vertices taking their phase from slot `t`. -/
def phBlock (t : S) : Finset V := univ.filter fun u => D.phaseIdx u = t

theorem card_phBlock (t : S) : #(D.phBlock t) ≤ B := by
  have hr : ∀ u ∈ D.phBlock t, D.bc u ∈ Finset.Ico
      ((D.mid (D.prev t) : ℤ) - D.len (D.prev t)) (D.mid t) := by
    intro u hu
    have hu' : D.phaseIdx u = t := (mem_filter.1 hu).2
    have := D.bc_range u
    rw [hu'] at this
    exact mem_Ico.2 this
  have hinj : Set.InjOn D.bc (D.phBlock t : Set V) := by
    intro u hu u' hu' he
    have h1 : D.phaseIdx u = t := (mem_filter.1 hu).2
    have h2 : D.phaseIdx u' = t := (mem_filter.1 hu').2
    rw [← D.zpow_bc u, ← D.zpow_bc u', h1, h2, he]
  calc #(D.phBlock t) ≤ #(Finset.Ico ((D.mid (D.prev t) : ℤ) - D.len (D.prev t)) (D.mid t)) :=
        card_le_card_of_injOn _ hr hinj
    _ ≤ B := by
        rw [Int.card_Ico]
        have h1 := D.len_le t
        have h2 := D.len_le (D.prev t)
        unfold mid
        omega

/-- The candidates of the slot of `u` on the side other than that of `u`. -/
def otherCand (u : V) : Finset V :=
  univ.filter fun u' => D.slot u' = D.slot u ∧ D.InCand u' ∧ D.candSide u' ≠ D.candSide u

theorem card_otherCand (u : V) : #(D.otherCand u) ≤ W := by
  set lo := if D.candSide u then D.mid (D.slot u) - W else D.mid (D.slot u)
  have hr : ∀ u' ∈ D.otherCand u, D.pos u' ∈ Finset.Ico lo (lo + W) := by
    intro u' hu'
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := (mem_filter.1 hu').2
    have hm : W ≤ D.mid (D.slot u) := by
      have := D.len_ge (D.slot u); unfold mid; omega
    rw [mem_Ico]
    have e : D.candSide u' = true ↔ D.mid (D.slot u) ≤ D.pos u' := by
      unfold candSide; rw [h1]; simp
    rw [h1] at h2 h3
    rcases Bool.eq_false_or_eq_true (D.candSide u) with hu | hu
    · have h5 : D.candSide u' = false := by rw [hu] at h4; simpa using h4
      have h6 : ¬ D.mid (D.slot u) ≤ D.pos u' := by rw [← e, h5]; simp
      simp only [lo, hu, ↓reduceIte]; omega
    · have h5 : D.candSide u' = true := by rw [hu] at h4; simpa using h4
      have h6 : D.mid (D.slot u) ≤ D.pos u' := e.1 h5
      simp only [lo, hu, Bool.false_eq_true, ↓reduceIte]; omega
  have hinj : Set.InjOn D.pos (D.otherCand u : Set V) := by
    intro u' hu' u'' hu'' he
    have h1 := (mem_filter.1 hu').2.1
    have h2 := (mem_filter.1 hu'').2.1
    rw [← D.pos_eq u', ← D.pos_eq u'', h1, h2, he]
  calc #(D.otherCand u) ≤ #(Finset.Ico lo (lo + W)) := card_le_card_of_injOn _ hr hinj
    _ = W := by rw [Nat.card_Ico]; omega

theorem phaseIdx_eq_of_candSide {u u' : V} (hs : D.slot u' = D.slot u)
    (hc : D.candSide u' = D.candSide u) : D.phaseIdx u' = D.phaseIdx u := by
  have hc' : D.mid (D.slot u) ≤ D.pos u' ↔ D.mid (D.slot u) ≤ D.pos u := by
    unfold candSide at hc; rw [hs] at hc; simpa using hc
  unfold phaseIdx
  rw [hs]
  by_cases h1 : D.pos u < D.mid (D.slot u)
  · have h2 : D.pos u' < D.mid (D.slot u) := by
      by_contra h; have := hc'.1 (by omega); omega
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ D.pos u' < D.mid (D.slot u) := fun h => by
      have := hc'.2 (by omega); omega
    rw [if_neg h1, if_neg h2]

theorem phaseIdx_cases (u : V) : D.phaseIdx u = D.slot u ∨ D.phaseIdx u = D.next (D.slot u) := by
  unfold phaseIdx; split_ifs <;> simp

theorem candSide_win (t : S) (side : Bool) {j : ℕ} (hj : j < W) :
    D.slot (D.win t side j) = t ∧ D.candSide (D.win t side j) = side := by
  obtain ⟨h1, h2⟩ := D.slot_pos_win t side hj
  refine ⟨h1, ?_⟩
  have hm : W ≤ D.mid t := by have := D.len_ge t; unfold mid; omega
  unfold candSide candStart at *
  rw [h1, h2]
  cases side <;> simp <;> omega

/-- The slots whose `vblF` can meet `vbl (s, side)`. -/
def phQ (s : S) (side : Bool) : Finset S :=
  insert s (insert (D.next s) ((range W).image fun i => D.phaseIdx (D.partner s side i)))

def coinQ (s : S) (side : Bool) : Finset S :=
  insert s ((range W).image fun i => D.slot (D.partner s side i))

def setQ (s : S) (side : Bool) : Finset S :=
  D.phQ s side ∪ (D.phQ s side).image D.prev ∪ D.coinQ s side

/-- The partners through which another event can meet `vbl (s, side)`. -/
def setZ (s : S) (side : Bool) : Finset V :=
  D.phBlock s ∪ D.phBlock (D.next s) ∪
    (range W).biUnion fun i => D.phBlock (D.phaseIdx (D.partner s side i)) ∪
      D.otherCand (D.partner s side i)

/-- The window event read through a partner. -/
def ofPartner (u : V) : S × Bool := (D.slot (P.mate u), D.candSide (P.mate u))

theorem inl_mem {s : S} {side : Bool} {x : S} (h : Sum.inl x ∈ D.vbl (s, side)) :
    x ∈ D.phQ s side := by
  rw [mem_vbl] at h
  simp only [phQ, mem_insert, mem_image, mem_range]
  rcases h with h | h | h | ⟨i, hi, h | h⟩
  · simp at h
  · exact Or.inl (Sum.inl_injective h)
  · exact Or.inr (Or.inl (Sum.inl_injective h))
  · exact absurd h.symm (D.offCoord_ne_inl _ _)
  · exact Or.inr (Or.inr ⟨i, hi, (Sum.inl_injective h).symm⟩)

theorem inrl_mem {s : S} {side : Bool} {x : S} (h : Sum.inr (Sum.inl x) ∈ D.vbl (s, side)) :
    x = s ∨ ∃ i < W, D.InCand (D.partner s side i) ∧ D.slot (D.partner s side i) = x := by
  rw [mem_vbl] at h
  rcases h with h | h | h | ⟨i, hi, h | h⟩
  · simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact Or.inl h
  · simp at h
  · simp at h
  · exact Or.inr ⟨i, hi, D.offCoord_inl h.symm⟩
  · simp at h

theorem inrr_mem {s : S} {side : Bool} {x : V} (h : Sum.inr (Sum.inr x) ∈ D.vbl (s, side)) :
    ∃ i < W, D.partner s side i = x := by
  rw [mem_vbl] at h
  rcases h with h | h | h | ⟨i, hi, h | h⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨i, hi, D.offCoord_inr h.symm⟩
  · simp at h

theorem mem_setZ_of_phase {s : S} {side : Bool} {u : V} (h : D.phaseIdx u ∈ D.phQ s side) :
    u ∈ D.setZ s side := by
  simp only [phQ, mem_insert, mem_image, mem_range] at h
  simp only [setZ, mem_union, mem_biUnion, mem_range, phBlock, mem_filter, mem_univ, true_and]
  rcases h with h | h | ⟨i, hi, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨i, hi, Or.inl h.symm⟩

theorem nbhd_sub (s : S) (side : Bool) :
    dependencyNbhd D.vbl (s, side) ⊆
      D.setQ s side ×ˢ univ ∪ (D.setZ s side).image D.ofPartner := by
  intro k' hk'
  rw [mem_dependencyNbhd, not_disjoint_iff] at hk'
  obtain ⟨-, c, hc, hc'⟩ := hk'
  obtain ⟨t, side'⟩ := k'
  rw [mem_vbl] at hc'
  rw [mem_union]
  rcases hc' with h | h | h | ⟨j, hj, h | h⟩
  · subst h
    refine Or.inl (mem_product.2 ⟨?_, mem_univ _⟩)
    simp only [setQ, coinQ, mem_union, mem_insert, mem_image, mem_range]
    rcases D.inrl_mem hc with h | ⟨i, hi, -, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, hi, h⟩)
  · subst h
    exact Or.inl (mem_product.2 ⟨mem_union.2 (Or.inl (mem_union.2 (Or.inl (D.inl_mem hc)))),
      mem_univ _⟩)
  · subst h
    refine Or.inl (mem_product.2 ⟨mem_union.2 (Or.inl (mem_union.2 (Or.inr ?_))), mem_univ _⟩)
    exact mem_image.2 ⟨_, D.inl_mem hc, D.prev_next t⟩
  · -- `c` is the offer coordinate of the partner `u'`
    set u' := D.partner t side' j
    have hk : D.ofPartner u' = (t, side') := by
      obtain ⟨h1, h2⟩ := D.candSide_win t side' hj
      simp only [ofPartner, u', partner, P.mate_mate, h1, h2]
    refine Or.inr (mem_image.2 ⟨u', ?_, hk⟩)
    subst h
    by_cases hin : D.InCand u'
    · rw [D.offCoord_of_inCand hin] at hc
      rcases D.inrl_mem hc with h | ⟨i, hi, hin', h⟩
      · apply D.mem_setZ_of_phase
        simp only [phQ, mem_insert]
        rcases D.phaseIdx_cases u' with e | e <;> rw [e, h] <;> simp
      · by_cases hcs : D.candSide u' = D.candSide (D.partner s side i)
        · apply D.mem_setZ_of_phase
          rw [D.phaseIdx_eq_of_candSide h.symm hcs]
          simp only [phQ, mem_insert, mem_image, mem_range]
          exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
        · simp only [setZ, mem_union, mem_biUnion, mem_range]
          refine Or.inr ⟨i, hi, Or.inr ?_⟩
          simp only [otherCand, mem_filter, mem_univ, true_and]
          exact ⟨h.symm, hin, hcs⟩
    · rw [D.offCoord_of_not_inCand hin] at hc
      obtain ⟨i, hi, h⟩ := D.inrr_mem hc
      apply D.mem_setZ_of_phase
      rw [← h]
      simp only [phQ, mem_insert, mem_image, mem_range]
      exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  · subst h
    set u' := D.partner t side' j
    have hk : D.ofPartner u' = (t, side') := by
      obtain ⟨h1, h2⟩ := D.candSide_win t side' hj
      simp only [ofPartner, u', partner, P.mate_mate, h1, h2]
    exact Or.inr (mem_image.2 ⟨u', D.mem_setZ_of_phase (D.inl_mem hc), hk⟩)

theorem card_phQ (s : S) (side : Bool) : #(D.phQ s side) ≤ W + 2 := by
  unfold phQ
  calc _ ≤ #(insert (D.next s) ((range W).image fun i => D.phaseIdx (D.partner s side i))) + 1 :=
        card_insert_le _ _
    _ ≤ #((range W).image fun i => D.phaseIdx (D.partner s side i)) + 1 + 1 := by
        gcongr; exact card_insert_le _ _
    _ ≤ #(range W) + 1 + 1 := by gcongr; exact card_image_le
    _ = W + 2 := by rw [card_range]

theorem card_setQ (s : S) (side : Bool) : #(D.setQ s side) ≤ 3 * W + 5 := by
  have h1 := D.card_phQ s side
  have h2 : #((D.phQ s side).image D.prev) ≤ W + 2 := card_image_le.trans h1
  have h3 : #(D.coinQ s side) ≤ W + 1 := by
    unfold coinQ
    calc _ ≤ #((range W).image fun i => D.slot (D.partner s side i)) + 1 := card_insert_le _ _
      _ ≤ #(range W) + 1 := by gcongr; exact card_image_le
      _ = W + 1 := by rw [card_range]
  unfold setQ
  calc _ ≤ #(D.phQ s side ∪ (D.phQ s side).image D.prev) + #(D.coinQ s side) := card_union_le _ _
    _ ≤ #(D.phQ s side) + #((D.phQ s side).image D.prev) + #(D.coinQ s side) := by
        gcongr; exact card_union_le _ _
    _ ≤ 3 * W + 5 := by omega

theorem card_setZ (s : S) (side : Bool) : #(D.setZ s side) ≤ 2 * B + W * (B + W) := by
  unfold setZ
  calc _ ≤ #(D.phBlock s ∪ D.phBlock (D.next s)) + #((range W).biUnion fun i =>
        D.phBlock (D.phaseIdx (D.partner s side i)) ∪ D.otherCand (D.partner s side i)) :=
        card_union_le _ _
    _ ≤ #(D.phBlock s) + #(D.phBlock (D.next s)) + ∑ i ∈ range W,
        #(D.phBlock (D.phaseIdx (D.partner s side i)) ∪ D.otherCand (D.partner s side i)) := by
        gcongr
        · exact card_union_le _ _
        · exact card_biUnion_le
    _ ≤ B + B + ∑ i ∈ range W, (B + W) := by
        gcongr with i
        · exact D.card_phBlock s
        · exact D.card_phBlock _
        · exact (card_union_le _ _).trans (add_le_add (D.card_phBlock _) (D.card_otherCand _))
    _ = 2 * B + W * (B + W) := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- **The dependency count.** -/
theorem card_nbhd (k : S × Bool) :
    #(dependencyNbhd D.vbl k) ≤ 2 * (3 * W + 5) + 2 * B + W * (B + W) := by
  obtain ⟨s, side⟩ := k
  calc _ ≤ #(D.setQ s side ×ˢ (univ : Finset Bool) ∪ (D.setZ s side).image D.ofPartner) :=
        card_le_card (D.nbhd_sub s side)
    _ ≤ #(D.setQ s side ×ˢ (univ : Finset Bool)) + #((D.setZ s side).image D.ofPartner) :=
        card_union_le _ _
    _ ≤ #(D.setQ s side) * 2 + #(D.setZ s side) := by
        rw [card_product, card_univ, Fintype.card_bool]
        exact Nat.add_le_add_left (card_image_le (f := D.ofPartner)) _
    _ ≤ 2 * (3 * W + 5) + 2 * B + W * (B + W) := by
        have := D.card_setQ s side; have := D.card_setZ s side; nlinarith

theorem card_nbhd_le (hB : B ≤ 252) (k : S × Bool) :
    #(dependencyNbhd D.vbl k) ≤ dBad := by
  have := D.card_nbhd k
  have h : 2 * (3 * W + 5) + 2 * B + W * (B + W) ≤ dBad := by
    rw [W_eq]; unfold dBad; nlinarith
  omega

end Count

end Slots

end CycleModel

end DomaticGirth336
