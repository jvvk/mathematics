import Mathlib

/-! # Labelling one component of the split graph

Every vertex `v` of a digraph is split into an out-half `(v, true)` and an in-half `(v, false)`.
An arc carries a nonzero label in `ZMod 2 × ZMod 2`, written `Bool → ZMod 2`. A two-colouring
`c` of the vertices says which coordinate each half reads. -/

set_option linter.unusedSectionVars false

namespace WeakOdd
open scoped Classical
open Finset

variable {V A : Type*} [Fintype V] [Fintype A] (s t : A → V)

/-- The arc `a` belongs to the semi-cut of the half `h`. -/
def Inc (h : V × Bool) (a : A) : Prop := (if h.2 then s a else t a) = h.1

noncomputable def sumAt (φ : A → Bool → ZMod 2) (c : V → Bool) (h : V × Bool) : ZMod 2 :=
  ∑ a, if Inc s t h a then φ a (c h.1) else 0

def Nonzero (φ : A → Bool → ZMod 2) : Prop := ∀ a, ∃ b, φ a b ≠ 0

variable {s t}

lemma Inc.eq {h h' : V × Bool} {a : A} (h1 : Inc s t h a) (h2 : Inc s t h' a)
    (hs : h.2 = h'.2) : h = h' := by
  unfold Inc at *; rw [hs] at h1; exact Prod.ext (h1.symm.trans h2) hs

lemma zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma sumAt_congr {φ φ' : A → Bool → ZMod 2} {c c' : V → Bool} {h : V × Bool}
    (hc : c h.1 = c' h.1) (hφ : ∀ a, Inc s t h a → φ a (c h.1) = φ' a (c h.1)) :
    sumAt s t φ c h = sumAt s t φ' c' h := by
  unfold sumAt; refine sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · rw [hφ a ha, hc]
  · rfl

lemma sumAt_update {φ : A → Bool → ZMod 2} {c : V → Bool} {h : V × Bool} {f : A}
    (hf : Inc s t h f) (g : Bool → ZMod 2) :
    sumAt s t (Function.update φ f g) c h = sumAt s t φ c h + φ f (c h.1) + g (c h.1) := by
  unfold sumAt
  rw [← add_sum_erase univ (fun a ↦ if Inc s t h a then Function.update φ f g a (c h.1) else 0)
      (mem_univ f), ← add_sum_erase univ (fun a ↦ if Inc s t h a then φ a (c h.1) else 0)
      (mem_univ f)]
  have : ∑ a ∈ univ.erase f, (if Inc s t h a then Function.update φ f g a (c h.1) else 0)
      = ∑ a ∈ univ.erase f, (if Inc s t h a then φ a (c h.1) else 0) :=
    sum_congr rfl fun a ha ↦ by rw [Function.update_of_ne (ne_of_mem_erase ha)]
  rw [this]; simp only [hf, ite_true, Function.update_self]
  generalize φ f (c h.1) = x; generalize g (c h.1) = y
  generalize (∑ a ∈ univ.erase f, if Inc s t h a then φ a (c h.1) else 0) = z
  revert x y z; decide

/-- Work from the leaves to the root: the arc from `h` towards the root is relabelled so that
`h` gets its demand, and the coordinate not read by `h` is set to one. -/
lemma relabel (d : V × Bool → ZMod 2) (c : V → Bool) (ρ : V × Bool → ℕ) (π : V × Bool → A)
    (φ₀ : A → Bool → ZMod 2) (h0 : Nonzero φ₀) (N : Finset (V × Bool))
    (hπ : ∀ h ∈ N, Inc s t h (π h) ∧ ∃ o, Inc s t o (π h) ∧ ρ o < ρ h) :
    ∃ φ, Nonzero φ ∧ (∀ h ∈ N, sumAt s t φ c h = d h) ∧
      ∀ a, (∀ h ∈ N, a ≠ π h) → φ a = φ₀ a := by
  induction N using Finset.induction_on_min_value ρ with
  | empty => exact ⟨φ₀, h0, by simp, fun _ _ ↦ rfl⟩
  | insert h N hN hmin ih =>
    obtain ⟨φ, h1, h2, h3⟩ := ih fun h' hh' ↦ hπ h' (mem_insert_of_mem hh')
    obtain ⟨hi, o, ho, hlt⟩ := hπ h (mem_insert_self _ _)
    refine ⟨Function.update φ (π h) fun b ↦
      if b = c h.1 then φ (π h) b + d h + sumAt s t φ c h else 1, ?_, ?_, ?_⟩
    · intro a
      by_cases ha : a = π h
      · subst ha; exact ⟨!c h.1, by simp⟩
      · rw [Function.update_of_ne ha]; exact h1 a
    · intro h' hh'
      rcases mem_insert.mp hh' with rfl | hh'
      · rw [sumAt_update hi]; simp only [ite_true]
        generalize φ _ _ = x; generalize d h' = y; generalize sumAt s t φ c h' = z
        revert x y z; decide
      · rw [← h2 h' hh']
        refine sumAt_congr rfl fun a ha ↦ ?_
        rw [Function.update_of_ne]
        rintro rfl
        have hne : h' ≠ h := fun e ↦ hN (e ▸ hh')
        have hoh : o ≠ h := fun e ↦ by subst e; exact lt_irrefl _ hlt
        have hho : h' ≠ o := fun e ↦ by have := hmin h' hh'; subst e; omega
        have a1 := mt (ha.eq hi) hne
        have a2 := mt (ho.eq hi) hoh
        have a3 := mt (ha.eq ho) hho
        revert a1 a2 a3
        generalize h'.2 = x; generalize h.2 = y; generalize o.2 = z
        revert x y z; decide
    · intro a ha
      rw [Function.update_of_ne (ha h (mem_insert_self _ _))]
      exact h3 a fun h' hh' ↦ ha h' (mem_insert_of_mem hh')

/-- Two labellings around `x` that differ in what `q` sees: one of them extends. -/
lemma toggle (d : V × Bool → ZMod 2) {x q : V × Bool} {f : A} (hx : Inc s t x f)
    (hq : Inc s t q f) (hxq : x ≠ q) (N : Finset (V × Bool)) (hxN : x ∉ N) (hqN : q ∉ N)
    (ρ : V × Bool → ℕ) (π : V × Bool → A)
    (hπ : ∀ h ∈ N, Inc s t h (π h) ∧ ¬ Inc s t x (π h) ∧ ∃ o, Inc s t o (π h) ∧ ρ o < ρ h)
    (c₀ c₁ : V → Bool) (hc : ∀ h, h ∈ N ∨ h = q → c₀ h.1 = c₁ h.1)
    (ψ₀ ψ₁ : A → Bool → ZMod 2) (h0 : Nonzero ψ₀) (h1 : Nonzero ψ₁)
    (hs0 : sumAt s t ψ₀ c₀ x = d x) (hs1 : sumAt s t ψ₁ c₁ x = d x)
    (hoff : ∀ a, a ≠ f → ψ₁ a = ψ₀ a) (hf : ψ₁ f (c₀ q.1) = ψ₀ f (c₀ q.1) + 1) :
    (∃ φ, Nonzero φ ∧ ∀ h, h = x ∨ h = q ∨ h ∈ N → sumAt s t φ c₀ h = d h) ∨
    (∃ φ, Nonzero φ ∧ ∀ h, h = x ∨ h = q ∨ h ∈ N → sumAt s t φ c₁ h = d h) := by
  obtain ⟨φ, a1, a2, a3⟩ := relabel d c₀ ρ π ψ₀ h0 N fun h hh ↦ ⟨(hπ h hh).1, (hπ h hh).2.2⟩
  have hxφ : ∀ a, Inc s t x a → φ a = ψ₀ a := fun a ha ↦
    a3 a fun h hh e ↦ (hπ h hh).2.1 (e ▸ ha)
  by_cases hq0 : sumAt s t φ c₀ q = d q
  · refine Or.inl ⟨φ, a1, ?_⟩
    rintro h (rfl | rfl | hh)
    · rw [← hs0]; exact sumAt_congr rfl fun a ha ↦ by rw [hxφ a ha]
    · exact hq0
    · exact a2 h hh
  · refine Or.inr ⟨Function.update φ f (ψ₁ f), ?_, ?_⟩
    · intro a
      by_cases ha : a = f
      · subst ha; simpa using h1 a
      · rw [Function.update_of_ne ha]; exact a1 a
    · rintro h (rfl | rfl | hh)
      · rw [← hs1]; refine sumAt_congr rfl fun a ha ↦ ?_
        by_cases e : a = f
        · subst e; simp
        · rw [Function.update_of_ne e, hxφ a ha, hoff a e]
      · rw [← sumAt_congr (hc h (Or.inr rfl)) (fun _ _ ↦ rfl), sumAt_update hq, hf, hxφ f hx]
        revert hq0; generalize ψ₀ f _ = u; generalize sumAt s t φ c₀ h = v; generalize d h = w
        revert u v w; decide
      · rw [← a2 h hh]; symm
        refine sumAt_congr (hc h (Or.inl hh)) fun a ha ↦ ?_
        rw [Function.update_of_ne]
        rintro rfl
        have b1 := mt (ha.eq hx) fun e ↦ hxN (e ▸ hh)
        have b2 := mt (ha.eq hq) fun e ↦ hqN (e ▸ hh)
        have b3 := mt (hx.eq hq) hxq
        revert b1 b2 b3
        generalize h.2 = u; generalize x.2 = v; generalize q.2 = w
        revert u v w; decide

end WeakOdd
