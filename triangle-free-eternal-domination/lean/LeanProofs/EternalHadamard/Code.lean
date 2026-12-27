import Mathlib

/-!
# Eternal domination on triangle-free graphs: the code and its counting facts

`ι` indexes `t` disjoint edges `(i, false) - (i, true)`; `ω` indexes `2 t - 1` further vertices ("words"),
and the word `w` is joined to `(i, β w i)` for every `i`.
The only property of the words that is used is `Code.const`: words that agree on `c` coordinates number at most `t / c`.
-/

set_option linter.unusedSectionVars false

namespace EternalHadamard
open Finset

variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

/-- `2 t - 1` words of length `t`; any set of words constant on a set `C` of coordinates has at most `t / |C|` members. -/
structure Code (β : ω → ι → Bool) (t : ℕ) : Prop where
  card_ι : Fintype.card ι = t
  card_ω : Fintype.card ω + 1 = 2 * t
  const : ∀ (C : Finset ι) (A : Finset ω) (f : ι → Bool),
    (∀ w ∈ A, ∀ i ∈ C, β w i = f i) → #C * #A ≤ t

/-- Number of words of `A` with digit `c` at `i`. -/
def cnt (β : ω → ι → Bool) (A : Finset ω) (i : ι) (c : Bool) : ℕ := #{w ∈ A | β w i = c}

variable {β : ω → ι → Bool} {t : ℕ}

lemma one_le_cnt {A : Finset ω} {i : ι} {c : Bool} : 1 ≤ cnt β A i c ↔ ∃ w ∈ A, β w i = c := by
  rw [cnt, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp [Finset.Nonempty]

lemma cnt_mono {A B : Finset ω} (h : A ⊆ B) (i : ι) (c : Bool) : cnt β A i c ≤ cnt β B i c :=
  card_le_card (filter_subset_filter _ h)

lemma cnt_add (A : Finset ω) (i : ι) (c : Bool) : cnt β A i c + cnt β A i (!c) = #A := by
  rw [cnt, cnt, ← card_filter_add_card_filter_not (s := A) (fun w => β w i = c)]
  congr 2; ext w; cases c <;> simp

lemma cnt_erase (A : Finset ω) (u : ω) (i : ι) (c : Bool) : cnt β A i c ≤ cnt β (A.erase u) i c + 1 := by
  rw [cnt, cnt, filter_erase]
  have := pred_card_le_card_erase (s := {w ∈ A | β w i = c}) (a := u); omega

lemma cnt_erase_of_ne {A : Finset ω} {u : ω} {i : ι} {c : Bool} (h : β u i ≠ c) :
    cnt β (A.erase u) i c = cnt β A i c := by
  rw [cnt, cnt, filter_erase, erase_eq_of_notMem]; simp [h]

lemma Code.cnt_le (H : Code β t) (A : Finset ω) (i : ι) (c : Bool) : cnt β A i c ≤ t := by
  have := H.const {i} {w ∈ A | β w i = c} (fun _ => c) (by simp)
  simpa [cnt] using this

lemma Code.le_cnt_univ (H : Code β t) (i : ι) (c : Bool) : t ≤ cnt β univ i c + 1 := by
  have h1 := cnt_add (β := β) univ i c
  have h2 := H.cnt_le univ i (!c)
  have h3 := H.card_ω
  rw [card_univ] at h1; omega

/-- A set nearly constant on two coordinates is small. -/
lemma Code.near (H : Code β t) {A : Finset ω} {i j : ι} (hij : i ≠ j) {c c' : Bool} {a b : ℕ}
    (ha : cnt β A i c ≤ a) (hb : cnt β A j c' ≤ b) : 2 * #A ≤ t + 2 * a + 2 * b := by
  set P := {w ∈ A | β w i = c}
  set Q := {w ∈ A | β w j = c'}
  have h := H.const {i, j} (A \ (P ∪ Q)) (fun k => if k = i then !c else !c') (by
    intro w hw k hk
    simp only [P, Q, mem_sdiff, mem_union, mem_filter, not_or, not_and] at hw
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · have := hw.2.1 hw.1; simp only [ite_true]; cases c <;> simpa using this
    · have := hw.2.2 hw.1; rw [ite_eq_right (Ne.symm hij)]; cases c' <;> simpa using this)
  rw [card_pair hij] at h
  have h1 : #A ≤ #(A \ (P ∪ Q)) + #(P ∪ Q) := by
    have := le_card_sdiff (P ∪ Q) A; omega
  have h2 := card_union_le P Q
  have ha' : #P ≤ a := ha
  have hb' : #Q ≤ b := hb
  omega

/-! ### Guards on the edges -/

/-- Edges with guards at both ends. -/
def dbl (Y : Finset (ι × Bool)) : Finset ι := {i | (i, false) ∈ Y ∧ (i, true) ∈ Y}

/-- Edges with no guard. -/
def emp (Y : Finset (ι × Bool)) : Finset ι := {i | (i, false) ∉ Y ∧ (i, true) ∉ Y}

lemma mem_dbl {Y : Finset (ι × Bool)} {i : ι} (b : Bool) : i ∈ dbl Y ↔ (i, b) ∈ Y ∧ (i, !b) ∈ Y := by
  cases b <;> simp [dbl, and_comm]

lemma mem_emp {Y : Finset (ι × Bool)} {i : ι} (b : Bool) : i ∈ emp Y ↔ (i, b) ∉ Y ∧ (i, !b) ∉ Y := by
  cases b <;> simp [emp, and_comm]

lemma card_guards (Y : Finset (ι × Bool)) : #Y + #(emp Y) = Fintype.card ι + #(dbl Y) := by
  have h : #Y = ∑ i : ι, ((if (i, false) ∈ Y then 1 else 0) + (if (i, true) ∈ Y then 1 else 0)) := by
    have : #Y = ∑ p : ι × Bool, if p ∈ Y then 1 else 0 := by simp
    rw [this, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
  rw [h, emp, dbl, card_filter, card_filter, ← card_univ, card_eq_sum_ones, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : (i, false) ∈ Y <;> by_cases h2 : (i, true) ∈ Y <;> simp [h1, h2]

lemma card_dbl_add_emp (Y : Finset (ι × Bool)) : #(dbl Y) + #(emp Y) ≤ Fintype.card ι := by
  rw [← card_union_of_disjoint, ← card_univ]
  · exact card_le_card (subset_univ _)
  · rw [disjoint_left]; intro i h1 h2
    exact ((mem_emp true).1 h2).1 ((mem_dbl true).1 h1).1

lemma card_dbl_add_emp_lt {Y : Finset (ι × Bool)} {i : ι} (h1 : i ∉ dbl Y) (h2 : i ∉ emp Y) :
    #(dbl Y) + #(emp Y) + 1 ≤ Fintype.card ι := by
  rw [← card_union_of_disjoint, ← card_univ]
  · exact card_lt_card (ssubset_univ_iff.2 fun h => by
      have := h ▸ mem_univ i
      rcases mem_union.1 this with h | h <;> contradiction)
  · rw [disjoint_left]; intro i h1 h2
    exact ((mem_emp true).1 h2).1 ((mem_dbl true).1 h1).1

/-! ### Matchings of unguarded words into guards -/

/-- The words of `M` can be matched into `Y` along edges of the graph. -/
def Matched (β : ω → ι → Bool) (M : Finset ω) (Y : Finset (ι × Bool)) : Prop :=
  ∃ φ : ω → ι × Bool, (∀ w ∈ M, φ w ∈ Y ∧ β w (φ w).1 = (φ w).2) ∧ Set.InjOn φ M

lemma Matched.exists_partner {M : Finset ω} {Y : Finset (ι × Bool)} (hc : #M = #Y)
    {φ : ω → ι × Bool} (h1 : ∀ w ∈ M, φ w ∈ Y ∧ β w (φ w).1 = (φ w).2) (h2 : Set.InjOn φ M)
    {y : ι × Bool} (hy : y ∈ Y) : ∃ w ∈ M, φ w = y := by
  have : M.image φ = Y := eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hz; exact (h1 w hw).1)
    (by rw [card_image_of_injOn h2, hc])
  rw [← this] at hy; simpa using hy

/-- The one use of Hall's theorem. -/
lemma Code.matched (H : Code β t) (ht : 28 ≤ t) {M : Finset ω} {Y : Finset (ι × Bool)}
    (hc : #M = #Y) (hM : t ≤ #M + 12) (hd : (dbl Y).Nonempty)
    (hn : ∀ y ∈ Y, ∃ w ∈ M, β w y.1 = y.2) : Matched β M Y := by
  classical
  let N : {w // w ∈ M} → Finset (ι × Bool) := fun w => {y ∈ Y | β w.1 y.1 = y.2}
  have hall : ∀ s : Finset {w // w ∈ M}, #s ≤ #(s.biUnion N) := by
    intro s
    by_contra hlt
    push Not at hlt
    set A : Finset ω := s.map (Function.Embedding.subtype _) with hA
    have hAs : #A = #s := card_map _
    have hAM : A ⊆ M := by
      intro w hw; obtain ⟨v, _, rfl⟩ := mem_map.1 hw; exact v.2
    set C : Finset (ι × Bool) := {y ∈ Y | ∀ w ∈ A, β w y.1 ≠ y.2} with hC
    have hun : s.biUnion N = Y \ C := by
      ext y
      simp only [mem_biUnion, N, mem_filter, mem_sdiff, hC, not_and, not_forall, hA, mem_map,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨w, hw, hy, h⟩
        exact ⟨hy, fun _ => ⟨w.1, ⟨w, hw, rfl⟩, by simpa using h⟩⟩
      · rintro ⟨hy, h⟩
        obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := h hy
        exact ⟨w, hw, hy, by simpa using h⟩
    have hCY : C ⊆ Y := filter_subset _ _
    have hcard : #(s.biUnion N) + #C = #Y := by
      rw [hun]; exact card_sdiff_add_card_eq_card hCY
    -- one neighbour at the double edge
    obtain ⟨i, hi⟩ := hd
    have hspos : 0 < #A := by omega
    obtain ⟨a, ha⟩ := card_pos.1 hspos
    have h1 : 1 ≤ #(s.biUnion N) := by
      rw [hun, Nat.one_le_iff_ne_zero, card_ne_zero]
      refine ⟨(i, β a i), mem_sdiff.2 ⟨?_, ?_⟩⟩
      · have := (mem_dbl (β a i)).1 hi; exact this.1
      · simp only [hC, mem_filter, not_and, not_forall]
        exact fun _ => ⟨a, ha, by simp⟩
    -- the words of `A` are constant on the coordinates of `C`
    have hinj : Set.InjOn Prod.fst (C : Set (ι × Bool)) := by
      rintro ⟨x, b⟩ hx ⟨y, b'⟩ hy (rfl : x = y)
      have e1 := (mem_filter.1 hx).2 a ha
      have e2 := (mem_filter.1 hy).2 a ha
      simp only at e1 e2
      cases hh : β a x <;> cases b <;> cases b' <;> simp_all
    have hconst := H.const (C.image Prod.fst) A (fun i => β a i) (by
      intro w hw i hi
      obtain ⟨⟨x, b⟩, hy, rfl⟩ := mem_image.1 hi
      have e1 := (mem_filter.1 hy).2 a ha
      have e2 := (mem_filter.1 hy).2 w hw
      simp only at e1 e2 ⊢
      cases h1 : β a x <;> cases h2 : β w x <;> cases b <;> simp_all)
    rw [card_image_of_injOn hinj] at hconst
    have hAle := card_le_card hAM
    rcases Nat.lt_or_ge #C 2 with hC2 | hC2
    · rcases Nat.lt_or_ge #C 1 with hC1 | hC1
      · omega
      · have hAeq : A = M := eq_of_subset_of_card_le hAM (by omega)
        obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #C)
        obtain ⟨w, hw, h⟩ := hn y (hCY hy)
        exact (mem_filter.1 hy).2 w (hAeq ▸ hw) h
    · have hA2 : 2 ≤ #A := by omega
      have h2C : 2 * #C ≤ t := by nlinarith
      have hsum : t ≤ #A + #C + 11 := by omega
      generalize #A = x at *
      generalize #C = c at *
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hC2
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2C
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsum
      nlinarith [Nat.zero_le (p * q), Nat.zero_le (p * r)]
  obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hall
  refine ⟨fun w => if h : w ∈ M then f ⟨w, h⟩ else f ⟨hn (hd.choose, true)
      ((mem_dbl true).1 hd.choose_spec).1 |>.choose,
      (hn (hd.choose, true) ((mem_dbl true).1 hd.choose_spec).1).choose_spec.1⟩, ?_, ?_⟩
  · intro w hw
    simpa [hw, N] using hfN ⟨w, hw⟩
  · intro v hv w hw h
    simp only [mem_coe] at hv hw
    simp only [hv, hw, dite_eq_left] at h
    simpa using hf h

end EternalHadamard
