/-
Staircase unimodality, V15 (Codex route 8): (n - j - 1) b_n(j) ≤ (j + 1) b_n(j + 1).
Dyck paths of semilength n with area j are encoded by AREA WORDS c_0, ..., c_{n-1} with c_0 = 0, c_i ≥ 0,
c_{i+1} ≤ c_i + 1, and area = ∑ c_i (classical bijection: c_i = height of the i-th north step's row,
e.g. Haglund, "The q,t-Catalan numbers and the space of diagonal harmonics", AMS 2008, Ch. 1).
Proof (double counting): raise a zero entry (not the first) to 1; a word of area j has ≥ n - j - 1 such zeros, and
a word of area j + 1 arises from at most j + 1 positions (its entries equal to 1).
-/
import Mathlib

namespace Staircase

open Finset

variable {n : ℕ}

/-- The area-word conditions. -/
def IsAreaWord (c : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, i.val = 0 → (c i : ℕ) = 0) ∧
  ∀ i j : Fin n, j.val = i.val + 1 → (c j : ℕ) ≤ c i + 1

/-- Area of a word. -/
def area (c : Fin n → Fin n) : ℕ := ∑ i, (c i : ℕ)

open Classical in
/-- `b n j` = number of area words of length `n` and area `j`. -/
noncomputable def b (n j : ℕ) : ℕ :=
  ((univ : Finset (Fin n → Fin n)).filter (fun c => IsAreaWord c ∧ area c = j)).card

/-- The number of nonzero entries is at most the area. -/
lemma card_ne_zero_le_area (c : Fin n → Fin n) :
    ((univ : Finset (Fin n)).filter (fun i => (c i : ℕ) ≠ 0)).card ≤ area c := by
  classical
  unfold area
  calc ((univ : Finset (Fin n)).filter (fun i => (c i : ℕ) ≠ 0)).card
      = ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => (c i : ℕ) ≠ 0), 1 := by simp
    _ ≤ ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => (c i : ℕ) ≠ 0), (c i : ℕ) :=
        sum_le_sum fun i hi => by
          simp only [mem_filter] at hi; exact Nat.one_le_iff_ne_zero.mpr hi.2
    _ ≤ ∑ i, (c i : ℕ) := sum_le_sum_of_subset (filter_subset _ _)

/-- The number of entries equal to `1` is at most the area. -/
lemma card_eq_one_le_area (c : Fin n → Fin n) :
    ((univ : Finset (Fin n)).filter (fun i => (c i : ℕ) = 1)).card ≤ area c := by
  classical
  refine le_trans (card_le_card ?_) (card_ne_zero_le_area c)
  intro i; simp only [mem_filter, mem_univ, true_and]; omega

open Classical in
/-- **V15.** `(n - j - 1) · b_n(j) ≤ (j + 1) · b_n(j + 1)`. -/
theorem v15 (n j : ℕ) : (n - j - 1) * b n j ≤ (j + 1) * b n (j + 1) := by
  set s := (univ : Finset (Fin n → Fin n)).filter (fun c => IsAreaWord c ∧ area c = j)
  set t := (univ : Finset (Fin n → Fin n)).filter (fun c => IsAreaWord c ∧ area c = j + 1)
  -- relation: c' is c with one zero entry (not the first) raised to 1
  let r : (Fin n → Fin n) → (Fin n → Fin n) → Prop := fun c c' =>
    ∃ i : Fin n, i.val ≠ 0 ∧ (c i : ℕ) = 0 ∧ (c' i : ℕ) = 1 ∧ ∀ k, k ≠ i → c' k = c k
  have key := Finset.card_mul_le_card_mul (r := r) (s := s) (t := t) (m := n - j - 1) (n := j + 1)
    ?above ?below
  · rw [mul_comm] at key; rw [mul_comm (j + 1)]; exact key
  case above =>
    intro c hc
    simp only [s, mem_filter, mem_univ, true_and] at hc
    obtain ⟨hw, ha⟩ := hc
    -- zero positions other than 0
    set Z := (univ : Finset (Fin n)).filter (fun i => i.val ≠ 0 ∧ (c i : ℕ) = 0)
    have hZ : n - j - 1 ≤ Z.card := by
      have h1 := card_ne_zero_le_area c
      rw [ha] at h1
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun i => (c i : ℕ) ≠ 0)
      simp only [card_univ, Fintype.card_fin, not_not] at hsplit
      -- zeros = Z ∪ {0} (when n > 0)
      have hz : ((univ : Finset (Fin n)).filter (fun i => (c i : ℕ) = 0)).card ≤ Z.card + 1 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · have : (univ : Finset (Fin n)).filter (fun i => (c i : ℕ) = 0) ⊆ insert ⟨0, hn⟩ Z := by
            intro i hi
            simp only [mem_filter, mem_univ, true_and] at hi
            by_cases h0 : i.val = 0
            · exact mem_insert.mpr (Or.inl (Fin.ext h0))
            · exact mem_insert_of_mem (by simp [Z, h0, hi])
          exact (card_le_card this).trans (card_insert_le _ _)
      omega
    refine hZ.trans ?_
    -- injection Z → bipartiteAbove
    have hn2 : ∀ i ∈ Z, 1 < n := by
      intro i hi; simp only [Z, mem_filter, mem_univ, true_and] at hi
      have := i.isLt; omega
    let raise : Fin n → (Fin n → Fin n) := fun i =>
      if h : 1 < n then Function.update c i ⟨1, h⟩ else c
    refine card_le_card_of_injOn raise ?_ ?_
    · intro i hi
      have hi' := hi
      simp only [Z, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi'
      have h1n := hn2 i hi
      simp only [bipartiteAbove, coe_filter, Set.mem_ofPred_eq, t, mem_filter, mem_univ, true_and]
      have hraise : raise i = Function.update c i ⟨1, h1n⟩ := by simp [raise, h1n]
      rw [hraise]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨i, hi'.1, hi'.2, by simp, fun k hk => by simp [hk]⟩⟩
      · intro k hk
        have : k ≠ i := by intro e; subst e; exact hi'.1 hk
        simp [this, hw.1 k hk]
      · intro p q hpq
        by_cases hq : q = i
        · subst hq; simp only [Function.update_self]
          have hp : p ≠ q := by intro e; rw [e] at hpq; omega
          simp [hp]
        · by_cases hp : p = i
          · subst hp
            have := hw.2 p q hpq
            simp only [Function.update_self, Function.update_of_ne hq]
            rw [hi'.2] at this; omega
          · simp only [Function.update_of_ne hq, Function.update_of_ne hp]; exact hw.2 p q hpq
      · -- area goes up by one
        unfold area at ha ⊢
        rw [← ha]
        have := Finset.sum_update_of_mem (s := univ) (f := fun k => ((c k : Fin n) : ℕ)) (mem_univ i)
        rw [Fintype.sum_eq_add_sum_compl i, Fintype.sum_eq_add_sum_compl i (fun k => (c k : ℕ))]
        simp only [Function.update_self, hi'.2]
        have hrest : ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ((Function.update c i ⟨1, h1n⟩ k : Fin n) : ℕ) =
            ∑ k ∈ ({i}ᶜ : Finset (Fin n)), (c k : ℕ) :=
          sum_congr rfl fun k hk => by
            simp only [mem_compl, mem_singleton] at hk; simp [hk]
        rw [hrest]; omega
    · intro i hi i' hi' he
      have h1n := hn2 i hi
      simp only [raise, h1n, dite_true] at he
      by_contra hne
      have := congrFun he i
      rw [Function.update_self, Function.update_of_ne hne] at this
      have hci : (c i : ℕ) = 0 := by
        have hi2 := Finset.mem_coe.mp hi
        simp only [Z, mem_filter, mem_univ, true_and] at hi2; exact hi2.2
      rw [← this] at hci; simp at hci
  case below =>
    intro c' hc'
    simp only [t, mem_filter, mem_univ, true_and] at hc'
    set O := (univ : Finset (Fin n)).filter (fun i => (c' i : ℕ) = 1)
    refine le_trans ?_ ((card_eq_one_le_area c').trans hc'.2.le)
    -- bipartiteBelow ⊆ image of O under "lower position i to 0"
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine le_trans (card_le_card (s := s.bipartiteBelow r c') (t := ∅) ?_) (by simp)
      intro c hc
      simp only [bipartiteBelow, mem_filter] at hc
      obtain ⟨i, _⟩ := hc.2; exact i.elim0
    let lower : Fin n → (Fin n → Fin n) := fun i => Function.update c' i ⟨0, hn⟩
    refine (card_le_card (t := O.image lower) ?_).trans card_image_le
    intro c hc
    simp only [bipartiteBelow, mem_filter] at hc
    obtain ⟨i, _, hci, hc'i, hk⟩ := hc.2
    refine mem_image.mpr ⟨i, by simp [O, hc'i], ?_⟩
    funext k
    by_cases h : k = i
    · subst h; simp only [lower, Function.update_self]; exact Fin.ext hci.symm
    · simp only [lower, Function.update_of_ne h]; exact hk k h

end Staircase
