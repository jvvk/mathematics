import LeanProofs.Slit236.Lemma5

/-!
# Stanley's Problems 236–237: Lemma 6, the cyclic weight of bilateral atoms

Square walks have steps `Step = Bool ⊕ Bool`: `inl true, inl false` are `N, S` and `inr true, inr false` are `E, W`.
A walk from the axis to the axis is a word of bilateral atoms, and its number of atoms is `zeros hv w`, its number of
visits to the axis. The cyclic weight is `c_s(m, i) = ∑ 1/zeros(w)` over walks of length `m` from the axis to the axis
with horizontal displacement `i` (`cs`).

The proof is the note's. Fix the number `a = 2v` of vertical steps.
* `v ≥ 1`: mark a vertical step (`mark_count`); the marked cycle is its reading from the marked step together with
  the level of the axis. Deleting the horizontal steps keeps the levels (`lev_eq`), leaving a marked cycle of
  primitive bridges, of which there are `2v h_v = 4^v` (`bridge_levels`, from `mark_count` and Lemma 5). The `h`
  horizontal steps go back after the marked step in `C(m-1, h)` ways (`shuffle_sum_head`).
* `v = 0`: the walk is `m` horizontal atoms.
* Pair splitting: a word of `2m` signs is a word of `m` pairs, `++` and `--` horizontal, `+-` and `-+` vertical
  (`unpair`), so the contributions add up to the words of `2m` signs with increment `2i`.

**`lemma6`**: `m c_s(m, i) = C(2m, m - i)` if `m - i` is even and `|i| ≤ m`, and `0` otherwise.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

/-- Square steps: vertical `inl`, horizontal `inr`. -/
abbrev Step := Bool ⊕ Bool

/-- Vertical displacement of a step. -/
def hv : Step → ℤ
  | .inl b => pm b
  | .inr _ => 0

/-- Horizontal displacement of a step. -/
def hd : Step → ℤ
  | .inl _ => 0
  | .inr b => pm b

/-- The cyclic weight `c_s(m, i)` of bilateral atoms, on walks. -/
noncomputable def cs (m : ℕ) (i : ℤ) : ℚ :=
  ∑ w ∈ (CW hv m).filter (fun w => inc hd w = i), ((zeros hv w : ℕ) : ℚ)⁻¹

/-- Words of `h` signs with increment `i`. -/
def NS (h : ℕ) (i : ℤ) : ℕ := ((AW Bool h).filter fun c => inc pm c = i).card

lemma inc_hv (u : List Step) : inc hv u = inc pm (lefts u) := by
  induction u with
  | nil => simp [inc]
  | cons x u ih => rcases x with b | b <;> simp [inc_cons, ih, hv]

lemma inc_hd (u : List Step) : inc hd u = inc pm (rights u) := by
  induction u with
  | nil => simp [inc]
  | cons x u ih => rcases x with b | b <;> simp [inc_cons, ih, hd]

/-! ### Levels -/

section Levels

variable {γ : Type*} (f : γ → ℤ)

/-- Heights at times `t ≤ m`. -/
def levAll (w : List γ) : Finset ℤ := (range (w.length + 1)).image fun t => ps f w t

variable {f}

lemma levAll_cons (x : γ) (l : List γ) :
    levAll f (x :: l) = insert 0 ((levAll f l).image fun y => f x + y) := by
  unfold levAll
  rw [List.length_cons, Finset.range_add_one', Finset.image_insert, Finset.map_eq_image, Finset.image_image,
    Finset.image_image]
  congr 1

lemma zero_mem_levAll (l : List γ) : (0 : ℤ) ∈ levAll f l :=
  Finset.mem_image.2 ⟨0, by simp, by simp [ps, inc]⟩

lemma lev_eq_levAll {w : List γ} (h : inc f w = 0) (hw : w ≠ []) : lev f w = levAll f w := by
  unfold lev levAll
  rw [Finset.range_add_one, Finset.image_insert]
  have h0 : ps f w w.length = 0 := by rw [ps, List.take_length, h]
  rw [h0, Finset.insert_eq_of_mem]
  refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 (List.length_pos_iff.2 hw), by simp [ps, inc]⟩

end Levels

lemma levAll_lefts (u : List Step) : levAll hv u = levAll pm (lefts u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rcases x with b | b
    · rw [levAll_cons, lefts_inl, levAll_cons, ih]; rfl
    · rw [levAll_cons, lefts_inr, ← ih]
      simp only [hv, zero_add, Finset.image_id']
      exact Finset.insert_eq_of_mem (zero_mem_levAll u)

/-- **Deleting the horizontal steps keeps the levels.** -/
lemma lev_eq {u : List Step} (hu : inc hv u = 0) (hl : lefts u ≠ []) : lev hv u = lev pm (lefts u) := by
  have hu' : u ≠ [] := by rintro rfl; exact hl rfl
  rw [lev_eq_levAll hu hu', lev_eq_levAll (by rw [← inc_hv]; exact hu) hl, levAll_lefts]

/-! ### Marked positions and rotations -/

lemma card_marks (w : List Step) :
    ((range w.length).filter fun p => (w[p]?).any Sum.isLeft).card = (lefts w).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', ← Finset.card_filter]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.any_some]
    rw [ih]
    rcases x with b | b <;> simp

lemma card_marks_bool (w : List Bool) :
    ((range w.length).filter fun p => (w[p]?).any fun _ => true).card = w.length := by
  rw [Finset.filter_true_of_mem fun p hp => by
    rw [List.getElem?_eq_getElem (Finset.mem_range.1 hp)]; rfl, Finset.card_range]

lemma length_lefts_rotate (w : List Step) (r : ℕ) : (lefts (w.rotate r)).length = (lefts w).length :=
  ((List.rotate_perm w r).filterMap _).length_eq

lemma inc_hd_rotate (w : List Step) (r : ℕ) : inc hd (w.rotate r) = inc hd w := inc_rotate w r

/-! ### The primitive bridges -/

/-- Marked cycles of primitive bridges: `∑_b |lev b|` over bridges of length `a`. -/
noncomputable def Bc (a : ℕ) : ℚ := ∑ b ∈ CW pm a, ((lev pm b).card : ℚ)

/-- **`2v h_v = 4^v` marked cycles of primitive bridges**, and none of odd length. -/
lemma bridge_levels (a : ℕ) (ha : 1 ≤ a) : Bc a = if Even a then 2 ^ a else 0 := by
  have hm := mark_count (f := pm) (fun _ => true) (fun _ => 1) (fun _ _ => rfl) a
  have hsub : (CW pm a).filter (fun u => (u[0]?).any fun _ => true) = CW pm a := by
    refine Finset.filter_true_of_mem fun u hu => ?_
    rw [List.getElem?_eq_getElem (by rw [(mem_CW.1 hu).1]; omega)]; rfl
  rw [hsub] at hm
  simp only [mul_one] at hm
  rw [Bc, ← hm]
  have e : ∀ w ∈ CW pm a, (((range a).filter fun p => (w[p]?).any fun _ => true).card : ℚ) / zeros pm w =
      ((a : ℕ) : ℚ) / zeros pm w := by
    intro w hw
    have := card_marks_bool w; rw [(mem_CW.1 hw).1] at this; rw [this]
  rw [Finset.sum_congr rfl e]
  split_ifs with h
  · obtain ⟨v, rfl⟩ := h
    rw [show v + v = 2 * v by ring, lemma5_bridge v (by omega), pow_mul]; norm_num
  · refine Finset.sum_eq_zero fun w hw => ?_
    exfalso
    obtain ⟨hl, hi⟩ := mem_CW.1 hw
    rw [inc_pm_eq, hl] at hi
    exact h ⟨w.count true, by omega⟩

/-! ### Splitting by the number of vertical steps -/

/-- The walks with `a` vertical steps, weighted by `1/zeros`. -/
noncomputable def Sv (m : ℕ) (i : ℤ) (a : ℕ) : ℚ :=
  ∑ w ∈ (CW hv m).filter (fun w => inc hd w = i ∧ (lefts w).length = a), ((zeros hv w : ℕ) : ℚ)⁻¹

lemma length_lefts_le (w : List Step) : (lefts w).length ≤ w.length := List.length_filterMap_le _ _

lemma cs_split (m : ℕ) (i : ℤ) : cs m i = ∑ a ∈ range (m + 1), Sv m i a := by
  rw [cs, ← Finset.sum_fiberwise_of_maps_to (g := fun w => (lefts w).length) (t := range (m + 1))]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Sv, Finset.filter_filter]
  · intro w hw
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have := length_lefts_le w
    rw [(mem_CW.1 (Finset.mem_filter.1 hw).1).1] at this; exact this

lemma sum_ite_card {X : Type*} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    ∑ x ∈ s, (if p x then (1 : ℚ) else 0) = ((s.filter p).card : ℚ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma card_AW (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    ((AW X n).card : ℚ) = (Fintype.card X : ℚ) ^ n := by
  induction n with
  | zero => rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_AW_zero]; simp
  | succ n ih =>
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_AW_succ]
    simp only [Nat.cast_one]
    rw [Finset.sum_congr rfl fun x _ => (by rw [← Nat.cast_one, ← Nat.cast_sum, ← Finset.card_eq_sum_ones] :
      ∑ u ∈ AW X n, (1 : ℚ) = (AW X n).card), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih, pow_succ]
    ring

/-- **Walks with `a ≥ 1` vertical steps**: `a S_a = C(m-1, a-1) (2v h_v) NS(m-a, i)`. -/
lemma Sv_pos (m : ℕ) (i : ℤ) (a : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    (a : ℚ) * Sv m i a = ((m - 1).choose (a - 1) : ℚ) * Bc a * NS (m - a) i := by
  classical
  set φ : List Step → ℚ := fun w => if inc hd w = i ∧ (lefts w).length = a then 1 else 0 with hφdef
  have hφ : ∀ w r, φ (w.rotate r) = φ w := by
    intro w r; simp only [hφdef, inc_hd_rotate, length_lefts_rotate]
  have hm := mark_count (f := hv) Sum.isLeft φ hφ m
  -- the left side is `a S_a`
  have hL : ∑ w ∈ CW hv m, (((range m).filter fun p => (w[p]?).any Sum.isLeft).card : ℚ) * φ w / zeros hv w =
      (a : ℚ) * Sv m i a := by
    rw [Sv, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hc := card_marks w
    rw [(mem_CW.1 hw).1] at hc
    rw [hc]
    simp only [hφdef]
    split_ifs with h
    · rw [h.2]; ring
    · ring
  -- the right side is a shuffle sum
  set F : List Bool → ℚ := fun b => if inc pm b = 0 then ((lev pm b).card : ℚ) else 0
  set G : List Bool → ℚ := fun c => if inc pm c = i then 1 else 0
  have hR : ∑ u ∈ (CW hv m).filter (fun u => (u[0]?).any Sum.isLeft), ((lev hv u).card : ℚ) * φ u =
      ∑ u ∈ (AW Step m).filter (fun u => (u[0]?).any Sum.isLeft ∧ (lefts u).length = a),
        F (lefts u) * G (rights u) := by
    rw [CW, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hφdef, F, G, inc_hv, inc_hd]
    by_cases h1 : (u[0]?).any Sum.isLeft = true
    · by_cases h2 : (lefts u).length = a
      · have hl : lefts u ≠ [] := by intro h; rw [h] at h2; simp at h2; omega
        by_cases h3 : inc pm (lefts u) = 0
        · rw [lev_eq (by rw [inc_hv]; exact h3) hl]
          by_cases h4 : inc pm (rights u) = i <;> simp [h1, h2, h3, h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [← hL, hm, hR, shuffle_sum_head]
  have hF : ∑ b ∈ AW Bool (a' + 1), F b = Bc (a' + 1) := by
    rw [Bc, CW, Finset.sum_filter]
  have hG : ∑ c ∈ AW Bool (m' - a'), G c = NS (m' + 1 - (a' + 1)) i := by
    rw [show m' + 1 - (a' + 1) = m' - a' by omega, NS, ← sum_ite_card]
  rw [hF, hG]; simp

lemma zeros_of_horizontal {w : List Step} (h : lefts w = []) : zeros hv w = w.length := by
  unfold zeros
  rw [Finset.filter_true_of_mem fun t _ => ?_, Finset.card_range]
  have e : lefts w = lefts (w.take t) ++ lefts (w.drop t) := by
    unfold lefts; rw [← List.filterMap_append, List.take_append_drop]
  rw [h] at e
  rw [inc_hv, (List.append_eq_nil_iff.1 e.symm).1]; rfl

/-- **Walks with no vertical steps**: `m S_0 = NS(m, i)`. -/
lemma Sv_zero (m : ℕ) (hm : 1 ≤ m) (i : ℤ) : (m : ℚ) * Sv m i 0 = NS m i := by
  classical
  have h := shuffle_sum (β := Bool) (γ := Bool) m 0 (fun _ => (m : ℚ)⁻¹) (fun c => if inc pm c = i then 1 else 0)
  rw [sum_AW_zero, Nat.choose_zero_right, Nat.sub_zero, sum_ite_card] at h
  have hS : Sv m i 0 = ∑ u ∈ (AW Step m).filter (fun u => (lefts u).length = 0),
      (fun _ => (m : ℚ)⁻¹) (lefts u) * (fun c => if inc pm c = i then (1 : ℚ) else 0) (rights u) := by
    rw [Sv, CW, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [inc_hv, inc_hd]
    by_cases h0 : (lefts u).length = 0
    · have hl : lefts u = [] := List.length_eq_zero_iff.1 h0
      rw [zeros_of_horizontal hl, mem_AW.1 hu, hl, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp_all [inc]
    · simp [h0]
  rw [hS, h]
  have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [NS, Nat.cast_one, one_mul]
  field_simp

/-! ### Pair splitting -/

/-- A word of `m` pairs of signs: `inl b` is the mixed pair `b, !b`, `inr b` the pure pair `b, b`. -/
def unpair : List Step → List Bool
  | [] => []
  | .inl b :: u => b :: (!b) :: unpair u
  | .inr b :: u => b :: b :: unpair u

/-- Reading a word of signs two at a time. -/
def pairUp : List Bool → List Step
  | b :: c :: x => (if c = b then .inr b else .inl b) :: pairUp x
  | _ => []

lemma length_unpair (u : List Step) : (unpair u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => rcases x with b | b <;> simp only [unpair, List.length_cons, ih] <;> ring

lemma inc_unpair (u : List Step) : inc pm (unpair u) = 2 * inc pm (rights u) := by
  induction u with
  | nil => simp [unpair, inc]
  | cons x u ih => rcases x with b | b <;> cases b <;> simp [unpair, inc_cons, ih] <;> ring

lemma pairUp_unpair (u : List Step) : pairUp (unpair u) = u := by
  induction u with
  | nil => rfl
  | cons x u ih => rcases x with b | b <;> cases b <;> simp [unpair, pairUp, ih]

lemma unpair_pairUp : ∀ (m : ℕ) (x : List Bool), x.length = 2 * m → unpair (pairUp x) = x ∧ (pairUp x).length = m
  | 0, x, h => by obtain rfl : x = [] := List.length_eq_zero_iff.1 (by omega); exact ⟨rfl, rfl⟩
  | m + 1, b :: c :: x, h => by
    obtain ⟨h1, h2⟩ := unpair_pairUp m x (by simp at h; omega)
    by_cases hbc : c = b
    · subst hbc; simp [pairUp, unpair, h1, h2]
    · refine ⟨?_, by simp [pairUp, hbc, h2]⟩
      simp only [pairUp, if_neg hbc, unpair, h1, List.cons.injEq, true_and, and_true]
      cases b <;> cases c <;> simp_all
  | m + 1, [], h => by simp at h
  | m + 1, [_], h => by simp at h; omega

/-- **Pair splitting**: `NS(2m, 2i) = ∑_a C(m, a) 2^a NS(m - a, i)`. -/
lemma pair_split (m : ℕ) (i : ℤ) :
    (NS (2 * m) (2 * i) : ℚ) = ∑ a ∈ range (m + 1), (m.choose a : ℚ) * 2 ^ a * NS (m - a) i := by
  classical
  have hbij : NS (2 * m) (2 * i) = ((AW Step m).filter fun u => inc pm (rights u) = i).card := by
    rw [NS]
    refine Finset.card_nbij' pairUp unpair ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hx ⊢
      obtain ⟨h1, h2⟩ := unpair_pairUp m x hx.1
      refine ⟨h2, ?_⟩
      have := inc_unpair (pairUp x); rw [h1, hx.2] at this; linarith
    · intro u hu
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hu ⊢
      exact ⟨by rw [length_unpair, hu.1], by rw [inc_unpair, hu.2]⟩
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hx
      exact (unpair_pairUp m x hx.1).1
    · intro u _; exact pairUp_unpair u
  rw [hbij, ← sum_ite_card]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => (lefts u).length) (t := range (m + 1))]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h := shuffle_sum (β := Bool) (γ := Bool) m a (fun _ => 1) (fun c => if inc pm c = i then 1 else 0)
    simp only [one_mul] at h
    rw [Finset.sum_filter] at h ⊢
    rw [h, sum_ite_card, ← Nat.cast_one, ← Nat.cast_sum, ← Finset.card_eq_sum_ones, card_AW, Fintype.card_bool]
    simp [NS]
  · intro u hu
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have := length_lefts_le u
    rw [mem_AW.1 hu] at this; exact this

/-! ### Assembly -/

lemma NS_eq_zero_of_odd {h : ℕ} {i : ℤ} (hp : ¬ Even ((h : ℤ) - i)) : NS h i = 0 := by
  rw [NS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hi
  rw [inc_pm_eq, mem_AW.1 hc] at hi
  exact hp ⟨(h : ℤ) - c.count true, by omega⟩

lemma NS_two (m : ℕ) (i : ℤ) :
    NS (2 * m) (2 * i) = if |i| ≤ m then (2 * m).choose ((m : ℤ) - i).toNat else 0 := by
  have hset : (AW Bool (2 * m)).filter (fun c => inc pm c = 2 * i) =
      (AW Bool (2 * m)).filter (fun c => (c.count true : ℤ) = m + i) := by
    refine Finset.filter_congr fun c hc => ?_
    rw [inc_pm_eq, mem_AW.1 hc]; push_cast; constructor <;> intro h <;> linarith
  rw [NS, hset]
  by_cases hneg : (m : ℤ) + i < 0
  · rw [if_neg (by rw [abs_le]; omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc; omega
  · have hset' : (AW Bool (2 * m)).filter (fun c => (c.count true : ℤ) = m + i) =
        (AW Bool (2 * m)).filter (fun c => c.count true = ((m : ℤ) + i).toNat) := by
      refine Finset.filter_congr fun c _ => ?_; omega
    rw [hset', card_count_true]
    split_ifs with h
    · rw [abs_le] at h
      exact Nat.choose_symm_of_eq_add (by omega)
    · rw [abs_le] at h
      exact Nat.choose_eq_zero_of_lt (by omega)

/-- The walk count by vertical steps, before pair splitting. -/
lemma mul_Sv (m : ℕ) (hm : 1 ≤ m) (i : ℤ) (a : ℕ) (ha : a ≤ m) :
    (m : ℚ) * Sv m i a = (m.choose a : ℚ) * (if a = 0 then 1 else Bc a) * NS (m - a) i := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [Sv_zero m hm]; simp
  · have h := Sv_pos m i a ha0 ha
    have hc : (m : ℚ) * ((m - 1).choose (a - 1) : ℚ) = (m.choose a : ℚ) * a := by
      have := Nat.add_one_mul_choose_eq (m - 1) (a - 1)
      rw [show m - 1 + 1 = m by omega, show a - 1 + 1 = a by omega] at this
      exact_mod_cast this
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [if_neg (by omega)]
    have e : Sv m i a = ((m - 1).choose (a - 1) : ℚ) * Bc a * NS (m - a) i / a := by
      rw [eq_div_iff ha', ← h]; ring
    rw [e]; field_simp; rw [hc]; ring

/-- **Lemma 6** (before evaluating the binomial): `m c_s(m, i) = NS(2m, 2i)` if `m - i` is even, else `0`. -/
theorem lemma6_NS (m : ℕ) (hm : 1 ≤ m) (i : ℤ) :
    (m : ℚ) * cs m i = if Even ((m : ℤ) - i) then (NS (2 * m) (2 * i) : ℚ) else 0 := by
  rw [cs_split, Finset.mul_sum,
    Finset.sum_congr rfl fun a ha => mul_Sv m hm i a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
  split_ifs with hp
  · rw [pair_split]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    · rw [if_neg (by omega), bridge_levels a ha0]
      split_ifs with he
      · rfl
      · rw [NS_eq_zero_of_odd (h := m - a) (i := i) (by
          rw [Nat.cast_sub ha']; intro h'; exact he (by
            have := hp.sub h'
            rw [show (m : ℤ) - i - ((m : ℤ) - a - i) = a by ring] at this
            exact_mod_cast this))]
        simp
  · refine Finset.sum_eq_zero fun a ha => ?_
    have ha' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [NS_eq_zero_of_odd (by simpa using hp)]; simp
    · rw [if_neg (by omega), bridge_levels a ha0]
      split_ifs with he
      · rw [NS_eq_zero_of_odd (h := m - a) (i := i) (by
          rw [Nat.cast_sub ha']; intro h'
          have he' : Even (a : ℤ) := by exact_mod_cast he
          exact hp (by rw [show (m : ℤ) - i = ((m : ℤ) - a - i) + a by ring]; exact h'.add he'))]
        simp
      · simp

/-- **Lemma 6**: `m c_s(m, i) = C(2m, m - i)` if `m - i` is even and `|i| ≤ m`, and `0` otherwise. -/
theorem lemma6 (m : ℕ) (hm : 1 ≤ m) (i : ℤ) :
    (m : ℚ) * cs m i = if Even ((m : ℤ) - i) ∧ |i| ≤ m then ((2 * m).choose ((m : ℤ) - i).toNat : ℚ) else 0 := by
  rw [lemma6_NS m hm, NS_two]
  by_cases h1 : Even ((m : ℤ) - i) <;> by_cases h2 : |i| ≤ m <;> simp [h1, h2]

/-- For odd `m`, `c_s(m, 1)` is the Catalan number `C_m` (used for 236(b)). -/
theorem cs_one (m : ℕ) (hm : Odd m) : cs m 1 = cat m := by
  obtain ⟨n, rfl⟩ := hm
  have h := lemma6 (2 * n + 1) (by omega) 1
  rw [if_pos ⟨by push_cast; exact ⟨n, by ring⟩, by rw [abs_one]; push_cast; omega⟩] at h
  rw [show ((2 * n + 1 : ℕ) : ℤ) - 1 = ((2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h
  have hsym := Nat.choose_succ_right_eq (2 * (2 * n + 1)) (2 * n)
  rw [show 2 * n + 1 = 2 * n + 1 from rfl, show 2 * (2 * n + 1) - 2 * n = 2 * n + 2 by omega] at hsym
  unfold cat
  have hm0 : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have e : cs (2 * n + 1) 1 = ((2 * (2 * n + 1)).choose (2 * n) : ℚ) / ((2 * n + 1 : ℕ) : ℚ) := by
    rw [eq_div_iff hm0, mul_comm, h]
  rw [e]
  have hs' : ((2 * (2 * n + 1)).choose (2 * n + 1) : ℚ) * (2 * n + 1) =
      ((2 * (2 * n + 1)).choose (2 * n) : ℚ) * (2 * n + 2) := by exact_mod_cast hsym
  push_cast
  field_simp
  linarith

end Slit236
