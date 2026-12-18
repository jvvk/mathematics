import Mathlib

/-!
# Wilf's identity for even `k`: the local swap of Section 6

Signatures are weakly decreasing functions `Fin k → ℤ`. A `D` step at row `i` subtracts `e i`, a `U` step at row `j`
adds `e j`. For signatures `α, γ`, the two-step paths `α → β → γ` of shape `DU` and those of shape `UD` are equinumerous,
by an explicit bijection: for `α ≠ γ` both sets are the same single pair of rows (or both empty); for `α = γ`, removing
from row `i` corresponds to adding to row `i + 1` (cyclically), since `α - e i` is legal iff `i` is the last row or
`α i > α (i+1)`, and `α + e (i+1)` is legal iff `i+1` is the first row or `α i > α (i+1)`.
-/

namespace WilfInvolution

open Finset

variable {k : ℕ}

/-- The unit vector at row `i`. -/
def e (i : Fin k) : Fin k → ℤ := Pi.single i 1

/-- `DU` two-step paths from `α` to `γ`, recorded by (removed row, added row); the intermediate must be a
signature. -/
def DU (α γ : Fin k → ℤ) : Finset (Fin k × Fin k) :=
  univ.filter fun p => Antitone (α - e p.1) ∧ α - e p.1 + e p.2 = γ

/-- `UD` two-step paths from `α` to `γ`, recorded by (removed row, added row). -/
def UD (α γ : Fin k → ℤ) : Finset (Fin k × Fin k) :=
  univ.filter fun p => Antitone (α + e p.2) ∧ α + e p.2 - e p.1 = γ

lemma e_apply (i j : Fin k) : e i j = if j = i then 1 else 0 := by
  simp [e, Pi.single_apply]

/-- Legality of a `U` step at `j`, pointwise. -/
lemma antitone_add_e_iff {α : Fin k → ℤ} (hα : Antitone α) (j : Fin k) :
    Antitone (α + e j) ↔ ∀ i : Fin k, i.val + 1 = j.val → α j < α i := by
  constructor
  · intro h i hij
    have hle : i ≤ j := by rw [Fin.le_def]; omega
    have := h hle
    have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
    have h1 : (α + e j) j = α j + 1 := by simp [e]
    have h2 : (α + e j) i = α i := by simp [e, Pi.single_apply, hne]
    rw [h1, h2] at this; omega
  · intro h a b hab
    simp only [Pi.add_apply, e_apply]
    have := hα hab
    by_cases hb : b = j
    · by_cases ha : a = j
      · subst ha; subst hb; simp
      · subst hb
        rw [if_pos rfl, if_neg ha]
        have hlt : a < b := lt_of_le_of_ne hab ha
        -- a ≤ (predecessor of b) and α a ≥ α pred > α b
        have hb0 : 0 < b.val := by rw [Fin.lt_def] at hlt; omega
        let p : Fin k := ⟨b.val - 1, by omega⟩
        have hp := h p (by simp [p]; omega)
        have hap : a ≤ p := by rw [Fin.le_def, Fin.lt_def] at *; simp [p]; omega
        have := hα hap
        omega
    · rw [if_neg hb]; split_ifs <;> omega

/-- Legality of a `D` step at `i`, pointwise. -/
lemma antitone_sub_e_iff {α : Fin k → ℤ} (hα : Antitone α) (i : Fin k) :
    Antitone (α - e i) ↔ ∀ j : Fin k, i.val + 1 = j.val → α j < α i := by
  constructor
  · intro h j hij
    have hle : i ≤ j := by rw [Fin.le_def]; omega
    have := h hle
    have hne : j ≠ i := by intro h'; rw [h'] at hij; omega
    have h1 : (α - e i) i = α i - 1 := by simp [e]
    have h2 : (α - e i) j = α j := by simp [e, Pi.single_apply, hne]
    rw [h1, h2] at this; omega
  · intro h a b hab
    simp only [Pi.sub_apply, e_apply]
    have := hα hab
    by_cases ha : a = i
    · by_cases hb : b = i
      · subst ha; subst hb; simp
      · subst ha
        rw [if_pos rfl, if_neg hb]
        have hlt : a < b := lt_of_le_of_ne hab (Ne.symm hb)
        have hk : a.val + 1 < k := by rw [Fin.lt_def] at hlt; omega
        let s : Fin k := ⟨a.val + 1, hk⟩
        have hs := h s (by simp [s])
        have hsb : s ≤ b := by rw [Fin.le_def, Fin.lt_def] at *; simp [s]; omega
        have := hα hsb
        omega
    · rw [if_neg ha]; split_ifs <;> omega

lemma e_ne {i j : Fin k} (h : i ≠ j) : e i j = 0 := by simp [e, Pi.single_apply, Ne.symm h]
lemma e_self (i : Fin k) : e i i = 1 := by simp [e]

/-- For `i ≠ j` and a signature `γ = α - e i + e j`, the `D`-first and `U`-first intermediates are legal
together. -/
lemma legal_swap {α γ : Fin k → ℤ} (hα : Antitone α) (hγ : Antitone γ) {i j : Fin k} (hij : i ≠ j)
    (hg : α - e i + e j = γ) : Antitone (α - e i) ↔ Antitone (α + e j) := by
  rw [antitone_sub_e_iff hα, antitone_add_e_iff hα]
  constructor
  · intro hD p hp
    -- β = α - e i is a signature and γ = β + e j is one too
    have hβ : Antitone (α - e i) := (antitone_sub_e_iff hα i).2 hD
    have hU := (antitone_add_e_iff hβ j).1 (by rw [hg]; exact hγ) p hp
    simp only [Pi.sub_apply, e_ne hij] at hU
    by_cases hpi : p = i
    · rw [hpi, e_self] at hU; rw [hpi]; omega
    · rw [e_ne (Ne.symm hpi)] at hU; omega
  · intro hU s hs
    have hβ : Antitone (α + e j) := (antitone_add_e_iff hα j).2 hU
    have hg' : α + e j - e i = γ := by rw [← hg]; abel
    have hD := (antitone_sub_e_iff hβ i).1 (by rw [hg']; exact hγ) s hs
    simp only [Pi.add_apply, e_ne (Ne.symm hij)] at hD
    have : 0 ≤ e j s := by unfold e; rw [Pi.single_apply]; split_ifs <;> norm_num
    omega

/-- The cyclic successor of a row. -/
def succRow (hk : 0 < k) (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

lemma ret_iff (α : Fin k → ℤ) (i j : Fin k) : α - e i + e j = α ↔ i = j := by
  constructor
  · intro h; by_contra hij
    have := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, e_self, e_ne (Ne.symm hij)] at this; omega
  · rintro rfl; abel

lemma ret_iff' (α : Fin k → ℤ) (i j : Fin k) : α + e j - e i = α ↔ i = j := by
  rw [show α + e j - e i = α - e i + e j by abel]; exact ret_iff α i j

/-- Removable rows of a signature correspond to addable rows under the cyclic successor. -/
lemma removable_iff_addable {α : Fin k → ℤ} (hα : Antitone α) (hk : 0 < k) (i : Fin k) :
    Antitone (α - e i) ↔ Antitone (α + e (succRow hk i)) := by
  rw [antitone_sub_e_iff hα, antitone_add_e_iff hα]
  by_cases hlast : i.val + 1 = k
  · -- last row: removal always legal; successor is row 0, addition always legal
    have h0 : (succRow hk i).val = 0 := by simp [succRow, hlast]
    constructor
    · intro _ p hp; omega
    · intro _ j hj; have := j.isLt; omega
  · have hs : (succRow hk i).val = i.val + 1 := by
      simp only [succRow]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    constructor
    · intro h p hp
      have hpi : p = i := by ext; omega
      subst hpi; exact h _ (by omega)
    · intro h j hj
      have hj' : j = succRow hk i := by ext; omega
      subst hj'; exact h i (by omega)

lemma succRow_injective (hk : 0 < k) : Function.Injective (succRow hk) := by
  intro a b h
  simp only [succRow, Fin.mk.injEq] at h
  ext
  have ha := a.isLt; have hb := b.isLt
  rcases Nat.lt_or_ge (a.val + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge (b.val + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have : b.val + 1 = k := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
  · have : a.val + 1 = k := by omega
    rw [Nat.mod_eq_of_lt h2, this, Nat.mod_self] at h; omega
  · omega

/-- **The local swap.** For signatures `α, γ`, `DU` and `UD` two-step paths from `α` to `γ` are equinumerous. -/
theorem card_DU_eq_card_UD {α γ : Fin k → ℤ} (hα : Antitone α) (hγ : Antitone γ) :
    (DU α γ).card = (UD α γ).card := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0; simp [DU, UD]
  by_cases hag : α = γ
  · subst hag
    have h1 : (DU α α).card = (univ.filter fun i => Antitone (α - e i)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [DU, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.1
      · intro p hp q hq h
        simp only [DU, mem_filter, mem_univ, true_and, ret_iff] at hp hq
        ext <;> simp_all
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨(i, i), by simp [DU, hi, ret_iff], rfl⟩
    have h2 : (UD α α).card = (univ.filter fun j => Antitone (α + e j)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; simp only [UD, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.1
      · intro p hp q hq h
        simp only [UD, mem_filter, mem_univ, true_and, ret_iff'] at hp hq
        ext <;> simp_all
      · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
        exact ⟨(j, j), by simp [UD, hj, ret_iff'], rfl⟩
    rw [h1, h2]
    refine Finset.card_bij (fun i _ => succRow hk i) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact (removable_iff_addable hα hk i).1 hi
    · intro a _ b _ h; exact succRow_injective hk h
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      -- surjectivity of a cyclic successor on a finite type
      have hsurj : Function.Surjective (succRow hk) :=
        Finite.injective_iff_surjective.1 (succRow_injective hk)
      obtain ⟨i, rfl⟩ := hsurj j
      exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact (removable_iff_addable hα hk i).2 hj, rfl⟩
  · have key : ∀ p : Fin k × Fin k, α - e p.1 + e p.2 = γ → p.1 ≠ p.2 := by
      intro p hp h; apply hag; rw [← hp, h]; abel
    unfold DU UD
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hl, hg⟩
      exact ⟨(legal_swap hα hγ (key p hg) hg).1 hl, by rw [← hg]; abel⟩
    · rintro ⟨hl, hg⟩
      have hg' : α - e p.1 + e p.2 = γ := by rw [← hg]; abel
      exact ⟨(legal_swap hα hγ (key p hg') hg').2 hl, hg'⟩

end WilfInvolution
