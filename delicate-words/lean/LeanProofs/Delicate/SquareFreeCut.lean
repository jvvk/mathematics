/-
# From a good cut to a set of continuations

`cost x i` bounds the weight lost at the cut `i` when all prefixes are forbidden that would complete
a square of period at least 47 within 141 letters. If the score at `i` exceeds the cost by more than
0.42, the remaining continuations form a `Side`.
-/
import LeanProofs.Delicate.SquareFreeCount
import LeanProofs.Delicate.Packing

namespace Delicate.Ternary

open Finset

/-- The letters of `x` as a function on places. -/
def at' (x : Word) (i : ℕ) : Option (Fin 3) := x[i]?

theorem SquareFree.sf {x : Word} (h : SquareFree x) : SF (at' x) x.length := by
  intro i p hp hi hs
  refine h ((x.drop i).take p) ?_ ?_
  · intro h0
    have := congrArg List.length h0
    simp at this; omega
  · have : (x.drop i).take p ++ (x.drop i).take p = (x.drop i).take (2 * p) := by
      rw [two_mul, List.take_add]
      congr 1
      refine List.ext_getElem? fun j => ?_
      by_cases hj : j < p
      · have := hs j hj
        simp only [at'] at this
        rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
          List.getElem?_drop, List.getElem?_drop, this]
        congr 1; omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rw [this]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Share of the weight that a forbidden prefix of length `t` can carry. -/
def share (t : ℕ) : ℚ := if t ≤ 141 then min 1 (1 / (H ^ (t - 1) * (118 / 1000))) else 0

def drop' (t : ℕ) : ℚ := share t - share (t + 1)

theorem share_nonneg (t : ℕ) : 0 ≤ share t := by
  have := H_pos
  unfold share; split_ifs <;> positivity

theorem share_anti (t : ℕ) : share (t + 1) ≤ share t := by
  have hH := H_pos
  have h1 := one_le_H
  by_cases h : t + 1 ≤ 141
  · rw [share, share, ite_eq_left h, ite_eq_left (by omega)]
    refine min_le_min_left _ (one_div_le_one_div_of_le (by positivity) ?_)
    gcongr
    omega
  · have : share (t + 1) = 0 := by simp [share, h]
    rw [this]; exact share_nonneg t

theorem drop'_nonneg (t : ℕ) : 0 ≤ drop' t := sub_nonneg.2 (share_anti t)

theorem sum_drop' {r : ℕ} (hr : r ≤ 142) : ∑ t ∈ Ico r 142, drop' t = share r := by
  have h : ∀ n, ∑ t ∈ Ico r (r + n), drop' t = share r - share (r + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, sum_Ico_succ_top (by omega), ih, drop']; ring
  have := h (142 - r)
  rw [show r + (142 - r) = 142 by omega] at this
  rw [this]; simp [share]

open Classical in
/-- Periods whose square could end `t` letters after the cut `i`. -/
noncomputable def threats (x : Word) (t i : ℕ) : Finset ℕ :=
  (Icc 47 i).filter fun p => Hit (at' x) x.length (i - p) p (p - t)

/-- Total share of the forbidden prefixes at the cut `i`. -/
noncomputable def cost (x : Word) (i : ℕ) : ℚ := ∑ t ∈ Ico 1 142, drop' t * (threats x t i).card

section
variable {E : Est}

theorem sum_biUnion_le_sum {ι β : Type*} [DecidableEq ι] [DecidableEq β] (s : Finset ι)
    (t : ι → Finset β) (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h1 := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t i ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

open Classical in
/-- Weight of the continuations with a given beginning. -/
theorem mass_prefix {w w₀ : Word} {A : ℕ} (h₀ : w₀.length ≤ A) :
    ∑ t ∈ (paths E.h w A).filter (fun t => w₀ <+: t), E.h (w ++ t) ≤ H ^ (A - w₀.length) := by
  have hH := H_pos
  by_cases hp : 0 < E.h (w ++ w₀)
  · calc _ ≤ ∑ t ∈ (paths E.h (w ++ w₀) (A - w₀.length)).image (w₀ ++ ·), E.h (w ++ t) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => E.h_nonneg _
          intro t ht
          obtain ⟨ht, s, rfl⟩ := mem_filter.1 ht
          obtain ⟨h1, h2⟩ := mem_filter.1 ht
          rw [mem_words, List.length_append] at h1
          refine mem_image.2 ⟨s, mem_filter.2 ⟨by rw [mem_words]; omega, fun k hk => ?_⟩, rfl⟩
          have := h2 (w₀.length + k) (by omega)
          rwa [List.take_length_add_append, ← List.append_assoc] at this
      _ = ∑ s ∈ paths E.h (w ++ w₀) (A - w₀.length), E.h (w ++ w₀ ++ s) := by
          rw [sum_image (by intro a _ b _ h; simpa using h)]
          simp only [List.append_assoc]
      _ ≤ H ^ (A - w₀.length) * E.h (w ++ w₀) := E.mass_le _ _ hp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (E.h_le_one _)
  · rw [sum_eq_zero]
    · positivity
    · intro t ht
      obtain ⟨ht, s, rfl⟩ := mem_filter.1 ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      have := h2 w₀.length h₀
      rw [List.take_left' rfl] at this
      exact absurd this hp

/-- What a square ending `r` letters after the cut says about the original word. -/
theorem hit_of_square {x t u : Word} {i r : ℕ} {a : Fin 3} (hi : i < x.length)
    (ha : x[i]? ≠ some a) (hr : 1 ≤ r) (hru : r ≤ u.length) (hrt : r ≤ t.length + 1)
    (h : (u ++ u) <:+ x.take i ++ (a :: t).take r) :
    u.length ≤ i ∧ Hit (at' x) x.length (i - u.length) u.length (u.length - r) ∧
      ∀ j < r, (a :: t)[j]? = x[i - u.length + j]? := by
  obtain ⟨X, hX⟩ := h
  have hlen := congrArg List.length hX
  simp only [List.length_append, List.length_take, List.length_cons] at hlen
  rw [min_eq_left (by omega), min_eq_left (by omega)] at hlen
  have hsq : ∀ y, X.length ≤ y → y < X.length + u.length →
      (x.take i ++ (a :: t).take r)[y]? = (x.take i ++ (a :: t).take r)[y + u.length]? := by
    intro y h1 h2
    rw [← hX]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e1 : (X ++ (u ++ u))[X.length + j]? = u[j]? := by
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
      congr 1; omega
    have e2 : (X ++ (u ++ u))[X.length + j + u.length]? = u[j]? := by
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      congr 1; omega
    rw [e1, e2]
  have old : ∀ y, y < i → (x.take i ++ (a :: t).take r)[y]? = x[y]? := by
    intro y hy
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hy]
  have new : ∀ j, j < r → (x.take i ++ (a :: t).take r)[i + j]? = (a :: t)[j]? := by
    intro j hj
    rw [List.getElem?_append_right (by simp), List.length_take, min_eq_left hi.le,
      Nat.add_sub_cancel_left, List.getElem?_take_of_lt hj]
  have key : ∀ j < r, (a :: t)[j]? = x[i - u.length + j]? := by
    intro j hj
    have := hsq (i - u.length + j) (by omega) (by omega)
    rw [old _ (by omega), show i - u.length + j + u.length = i + j by omega, new j hj] at this
    exact this.symm
  refine ⟨by omega, ⟨by omega, by omega, ?_, ?_⟩, key⟩
  · have := key 0 (by omega)
    simp only [List.getElem?_cons_zero, add_zero] at this
    simp only [at']
    rw [← this, show i - u.length + u.length = i by omega]
    exact fun h => ha h.symm
  · intro z hz hz'
    have := hsq z (by omega) (by omega)
    rw [old _ (by omega), old _ (by omega)] at this
    exact this

open Classical in
/-- **A good cut gives a side.** -/
theorem side_of_cut {x : Word} {i A : ℕ} (hi : i < x.length) (hA : 191 ≤ A) (hA' : A ≤ 490)
    (hq : 42 / 100 + cost x i ≤ E.q (x.take i) (x.getD i 0)) (hc : 0 < cost x i ∨
      42 / 100 < E.q (x.take i) (x.getD i 0)) :
    ∃ a S, x[i]? ≠ some a ∧ Side E (x.take i) a A S := by
  have hH := H_pos
  set P := x.take i with hP
  set b := x.getD i 0 with hb
  have hq0 : 42 / 100 < E.q P b := by rcases hc with h | h <;> linarith
  obtain ⟨hne, hpos, hm⟩ := E.score P b hq0
  set a := E.alt P b with ha
  have hxa : x[i]? ≠ some a := by
    rw [List.getElem?_eq_getElem hi]
    intro h
    apply hne
    rw [← Option.some.inj h, hb, List.getD_eq_getElem _ _ hi]
  set G := (paths E.h (P ++ [a]) A).filter fun v => Legal 46 (P ++ [a] ++ v)
  set R : ℕ → Finset Word := fun p => (paths E.h (P ++ [a]) A).filter fun t =>
    ∃ u : Word, u.length = p ∧ ∃ r, 1 ≤ r ∧ r ≤ 141 ∧ r ≤ p ∧ (u ++ u) <:+ P ++ (a :: t).take r
  have hR : ∀ p, 47 ≤ p → ∑ t ∈ R p, E.h (P ++ [a] ++ t) ≤
      (∑ t ∈ (Ico 1 142).filter (fun t => p ∈ threats x t i), drop' t) *
        (H ^ A * E.h (P ++ [a])) := by
    intro p hp
    rcases (R p).eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
    · rw [he, sum_empty]
      have := E.h_nonneg (P ++ [a])
      exact mul_nonneg (sum_nonneg fun _ _ => drop'_nonneg _) (by positivity)
    · obtain ⟨ht₀, u₀, hu₀, r₀, h1, h2, h3, h4⟩ := mem_filter.1 ht₀
      have htl := mem_words.1 (mem_filter.1 ht₀).1
      obtain ⟨k1, k2, -⟩ := hit_of_square hi hxa h1 (hu₀ ▸ h3) (by omega) h4
      rw [hu₀] at k1 k2
      -- the least admissible length
      have hex : ∃ r, 1 ≤ r ∧ r ≤ 141 ∧ Hit (at' x) x.length (i - p) p (p - r) := ⟨r₀, h1, h2, k2⟩
      set r := Nat.find hex with hr
      obtain ⟨r1, r2, r3⟩ := Nat.find_spec hex
      have hsum : share r ≤ ∑ t ∈ (Ico 1 142).filter (fun t => p ∈ threats x t i), drop' t := by
        rw [← sum_drop' (r := r) (by omega)]
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => drop'_nonneg _
        rw [mem_Ico] at ht
        refine mem_filter.2 ⟨mem_Ico.2 ⟨by omega, ht.2⟩, mem_filter.2 ⟨mem_Icc.2 ⟨hp, k1⟩, ?_⟩⟩
        obtain ⟨m1, m2, m3, m4⟩ := r3
        exact ⟨by omega, m2, m3, fun z hz hz' => m4 z (by omega) hz'⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum
        (by have := E.h_nonneg (P ++ [a]); positivity))
      have hsh : share r = min 1 (1 / (H ^ (r - 1) * (118 / 1000))) := by
        rw [share, ite_eq_left r2]
      rw [hsh, min_mul_of_nonneg _ _ (by have := E.h_nonneg (P ++ [a]); positivity), le_min_iff]
      constructor
      · rw [one_mul]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => E.h_nonneg _) (E.mass_le A _ hpos)
      · set w₀ := ((x.drop (i - p)).take r).tail with hw₀
        have hw₀l : w₀.length = r - 1 := by
          have : r ≤ r₀ := Nat.find_min' hex ⟨h1, h2, k2⟩
          simp [hw₀]; omega
        have hsub : R p ⊆ (paths E.h (P ++ [a]) A).filter (fun t => w₀ <+: t) := by
          intro t ht
          obtain ⟨ht, u, hu, r', h1', h2', h3', h4'⟩ := mem_filter.1 ht
          have htl' := mem_words.1 (mem_filter.1 ht).1
          obtain ⟨-, j2, j3⟩ := hit_of_square hi hxa h1' (hu ▸ h3') (by omega) h4'
          rw [hu] at j2 j3
          have hle : r ≤ r' := Nat.find_min' hex ⟨h1', h2', j2⟩
          refine mem_filter.2 ⟨ht, ?_⟩
          have e : (x.drop (i - p)).take r = (a :: t).take r := by
            refine List.ext_getElem? fun j => ?_
            by_cases hj : j < r
            · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
                j3 j (by omega)]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          rw [hw₀, e]
          obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
          rw [hm, List.take_succ_cons, List.tail_cons]
          exact List.take_prefix _ _
        refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => E.h_nonneg _) ?_
        refine le_trans (mass_prefix (by omega)) ?_
        rw [hw₀l]
        have h5 := E.h_low _ hpos
        rw [show H ^ A = H ^ (A - (r - 1)) * H ^ (r - 1) by rw [← pow_add]; congr 1; omega]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        nlinarith [pow_pos hH (A - (r - 1)), pow_pos hH (r - 1),
          mul_pos (pow_pos hH (A - (r - 1))) (pow_pos hH (r - 1))]
  set Bad := (Icc 47 i).biUnion R
  refine ⟨a, G \ Bad, hxa, hpos, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · exact (mem_filter.1 (mem_sdiff.1 ht).1).1
  · exact (mem_filter.1 (mem_sdiff.1 ht).1).2
  · have h1 := hm A (by omega)
    have h2 : ∑ t ∈ G, E.h (P ++ [a] ++ t) ≤ ∑ t ∈ G \ Bad, E.h (P ++ [a] ++ t) +
        ∑ t ∈ Bad, E.h (P ++ [a] ++ t) := by
      rw [← sum_union sdiff_disjoint]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => E.h_nonneg _
      intro t ht
      by_cases hb : t ∈ Bad
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.2 ⟨ht, hb⟩)
    have h3 : ∑ t ∈ Bad, E.h (P ++ [a] ++ t) ≤ cost x i * (H ^ A * E.h (P ++ [a])) := by
      refine le_trans (sum_biUnion_le_sum _ _ _ fun _ => E.h_nonneg _) ?_
      refine le_trans (sum_le_sum fun p hp => hR p (mem_Icc.1 hp).1) ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_of_eq ?_)
        (by have := E.h_nonneg (P ++ [a]); positivity)
      simp_rw [sum_filter]
      rw [sum_comm, cost]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext p
      simp [threats]
    have h4 : (0 : ℚ) < H ^ A * E.h (P ++ [a]) := by positivity
    nlinarith
  · intro t ht u hu r h1 h2 h3 hs
    refine (mem_sdiff.1 ht).2 (mem_biUnion.2 ⟨u.length, ?_, ?_⟩)
    · have htl := mem_words.1 (mem_filter.1 (mem_filter.1 (mem_sdiff.1 ht).1).1).1
      exact mem_Icc.2 ⟨hu, (hit_of_square hi hxa h1 h3 (by omega) hs).1⟩
    · exact mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 ht).1).1, u, rfl, r, h1, h2, h3, hs⟩

end
end Delicate.Ternary
