import LeanProofs.CubeTiling.Weights2
import LeanProofs.CubeTiling.Dumas.AverageRounding

/-!
# Proposition 8.1: almost all groups can be placed
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset RandomTree.Rounding

variable {M m : ℕ} [NeZero M]

/-- A representative of the slot of `z`. -/
def rep (z : ZMod M) : ZMod M := if z.val ≤ (-1 - z).val then z else -1 - z

theorem rep_or (z : ZMod M) : rep z = z ∨ rep z = -1 - z := by
  unfold rep; split_ifs <;> simp

theorem rep_reflect (z : ZMod M) : rep (-1 - z) = rep z := by
  unfold rep
  rw [show -1 - (-1 - z) = z by ring]
  split_ifs with a b b
  · exact ZMod.val_injective M (le_antisymm a b)
  · rfl
  · rfl
  · omega

theorem rep_eq_iff {u v : ZMod M} : rep u = rep v ↔ Same u v := by
  constructor
  · intro h
    rcases rep_or u with a | a <;> rcases rep_or v with b | b <;> rw [a, b] at h
    · left; exact h
    · right; exact h
    · right; linear_combination -h
    · left; linear_combination -h
  · rintro (h | h)
    · rw [h]
    · rw [h, rep_reflect]

theorem eq_of_rep {u v : ZMod M} (h : rep u = v) : u = v ∨ u = -1 - v := by
  rcases rep_or u with a | a <;> rw [a] at h
  · left; exact h
  · right; linear_combination -h

/-- Two roles other than the pair `x,y` determine the option. -/
theorem lab_det {A B : ZMod M} {k l : Fin 4} (hkl : k ≠ l) (h1 : ¬(k = 0 ∧ l = 1))
    (h2 : ¬(k = 1 ∧ l = 0)) {o o' : ZMod M × ZMod M} (hk : lab A B k o = lab A B k o')
    (hl : lab A B l o = lab A B l o') : o = o' := by
  obtain ⟨x, p⟩ := o
  obtain ⟨x', p'⟩ := o'
  have e0 : ∀ x p : ZMod M, lab A B 0 (x, p) = x := fun _ _ => rfl
  have e1 : ∀ x p : ZMod M, lab A B 1 (x, p) = A - x := fun _ _ => rfl
  have e2 : ∀ x p : ZMod M, lab A B 2 (x, p) = p := fun _ _ => rfl
  have e3 : ∀ x p : ZMod M, lab A B 3 (x, p) = x + B - p := fun _ _ => rfl
  have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have main : x = x' ∧ p = p' := by
    rcases h4 k with rfl | rfl | rfl | rfl <;> rcases h4 l with rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3] at hk hl <;> first
      | exact absurd rfl hkl
      | exact absurd ⟨rfl, rfl⟩ h1
      | exact absurd ⟨rfl, rfl⟩ h2
      | (have hx : x = x' := by
          first
          | linear_combination hk
          | linear_combination hl
          | linear_combination -hk
          | linear_combination -hl
          | linear_combination hk + hl
         refine ⟨hx, ?_⟩
         first
         | linear_combination hk
         | linear_combination hl
         | linear_combination hx - hk
         | linear_combination hx - hl)
  exact Prod.ext main.1 main.2

namespace Setting

variable {I R : ZMod M → ℝ} {r e : ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}

/-- The number of options, over all groups, with prescribed labels in two roles. -/
theorem pair_count {θ : ℝ} (hθ : ∀ g, (#(J.filter fun i => A i = g) : ℝ) ≤ θ * M)
    (hJ : (#J : ℝ) ≤ M) (hI : ∀ z, I (-1 - z) = I z) {k l : Fin 4} (hkl : k ≠ l) (a b : ZMod M) :
    ∑ i ∈ J, ∑ o ∈ opts I (A i) (B i),
      (if lab (A i) (B i) k o = a ∧ lab (A i) (B i) l o = b then (1 : ℝ) else 0) ≤
      θ * M * M + M := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hθ0 : 0 ≤ θ * M := (Nat.cast_nonneg _).trans (hθ 0)
  by_cases h : (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0)
  · have h1 : ∀ i ∈ J, ∑ o ∈ opts I (A i) (B i),
        (if lab (A i) (B i) k o = a ∧ lab (A i) (B i) l o = b then (1 : ℝ) else 0) ≤
        if A i = a + b then (M : ℝ) else 0 := by
      intro i _
      split_ifs with hA
      · refine le_trans (Finset.sum_le_sum fun o _ => ?_) (T_le (I := I) (A := A i) (B := B i) hI k a)
        by_cases c : lab (A i) (B i) k o = a <;> by_cases d : lab (A i) (B i) l o = b <;> simp [c, d]
      · refine le_of_eq (Finset.sum_eq_zero fun o _ => ?_)
        rw [ite_eq_right_iff]
        rintro ⟨c, d⟩
        refine absurd ?_ hA
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← c, ← d] <;> simp [lab]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (hθ (a + b)) hM.le]
  · rw [not_or] at h
    have h1 : ∀ i ∈ J, ∑ o ∈ opts I (A i) (B i),
        (if lab (A i) (B i) k o = a ∧ lab (A i) (B i) l o = b then (1 : ℝ) else 0) ≤ 1 := by
      intro i _
      rw [Finset.sum_boole]
      have : #((opts I (A i) (B i)).filter fun o =>
          lab (A i) (B i) k o = a ∧ lab (A i) (B i) l o = b) ≤ 1 :=
        Finset.card_le_one.2 fun o ho o' ho' => by
          rw [mem_filter] at ho ho'
          exact lab_det hkl h.1 h.2 (ho.2.1.trans ho'.2.1.symm) (ho.2.2.trans ho'.2.2.symm)
      exact_mod_cast this
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    nlinarith [mul_nonneg hθ0 hM.le]

end Setting

/-- Edges: a group of `J` with one of its options. -/
abbrev Edge (I : ZMod M → ℝ) (J : Finset (Fin m)) (A B : Fin m → ZMod M) : Type :=
  Σ i : {i // i ∈ J}, {o // o ∈ opts I (A i) (B i)}

/-- Vertices of an edge: the group and the four slots. -/
def verts {I : ZMod M → ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M} (q : Edge I J A B) :
    Finset (Fin m ⊕ ZMod M) :=
  insert (Sum.inl q.1.1) (univ.image fun k => Sum.inr (rep (lab (A q.1) (B q.1) k q.2.1)))

section Edges

variable {I : ZMod M → ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}

theorem sum_edge (F : Fin m → ZMod M × ZMod M → ℝ) :
    ∑ q : Edge I J A B, F q.1 q.2 = ∑ i ∈ J, ∑ o ∈ opts I (A i) (B i), F i o := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort J]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort (opts I (A i) (B i))]

theorem inl_mem {q : Edge I J A B} {i : Fin m} : Sum.inl i ∈ verts q ↔ q.1.1 = i := by
  simp [verts, eq_comm]

theorem inr_mem {q : Edge I J A B} {v : ZMod M} :
    Sum.inr v ∈ verts q ↔ ∃ k, rep (lab (A q.1) (B q.1) k q.2.1) = v := by
  simp [verts]

theorem card_verts (q : Edge I J A B) : #(verts q) ≤ 5 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := (univ : Finset (Fin 4)))
    (f := fun k => (Sum.inr (rep (lab (A q.1) (B q.1) k q.2.1)) : Fin m ⊕ ZMod M))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem inc_inr_le (v : ZMod M) (q : Edge I J A B) :
    inc verts (Sum.inr v) q ≤ ∑ k, ((if lab (A q.1) (B q.1) k q.2.1 = v then (1 : ℝ) else 0) +
      if lab (A q.1) (B q.1) k q.2.1 = -1 - v then 1 else 0) := by
  unfold inc
  have hnn : ∀ k, (0 : ℝ) ≤ (if lab (A q.1) (B q.1) k q.2.1 = v then (1 : ℝ) else 0) +
      if lab (A q.1) (B q.1) k q.2.1 = -1 - v then 1 else 0 := fun k => by
    split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨k, hk⟩ := inr_mem.1 h
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => hnn k) (mem_univ k))
    rcases eq_of_rep hk with h1 | h1
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
  · exact Finset.sum_nonneg fun k _ => hnn k

theorem sum_L_eq (v : ZMod M) (w : Fin m → ZMod M × ZMod M → ℝ) :
    ∑ q : Edge I J A B, w q.1 q.2 *
      ∑ k, ((if lab (A q.1) (B q.1) k q.2.1 = v then (1 : ℝ) else 0) +
        if lab (A q.1) (B q.1) k q.2.1 = -1 - v then 1 else 0) =
      ∑ i ∈ J, L I (A i) (B i) v (w i) := by
  rw [sum_edge fun i o => w i o * ∑ k, ((if lab (A i) (B i) k o = v then (1 : ℝ) else 0) +
        if lab (A i) (B i) k o = -1 - v then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold L T
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun o _ => ?_
  rw [mul_add]; simp

theorem pair_ind (u v : ZMod M) (huv : u ≠ v) (q : Edge I J A B) :
    inc verts (Sum.inr u) q * inc verts (Sum.inr v) q ≤
      ∑ k, ∑ l, if k = l then 0 else ∑ a ∈ ({u, -1 - u} : Finset (ZMod M)),
        ∑ b ∈ ({v, -1 - v} : Finset (ZMod M)),
          if lab (A q.1) (B q.1) k q.2.1 = a ∧ lab (A q.1) (B q.1) l q.2.1 = b then (1 : ℝ) else 0 := by
  have hnn : ∀ k l, (0 : ℝ) ≤ if k = l then 0 else ∑ a ∈ ({u, -1 - u} : Finset (ZMod M)),
        ∑ b ∈ ({v, -1 - v} : Finset (ZMod M)),
          if lab (A q.1) (B q.1) k q.2.1 = a ∧ lab (A q.1) (B q.1) l q.2.1 = b then (1 : ℝ) else 0 := by
    intro k l
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  unfold inc
  split_ifs with h1 h2
  · obtain ⟨k, hk⟩ := inr_mem.1 h1
    obtain ⟨l, hl⟩ := inr_mem.1 h2
    have hkl : k ≠ l := by rintro rfl; exact huv (hk.symm.trans hl)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hnn k l)
      (mem_univ k))
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnn k l) (mem_univ l))
    rw [ite_eq_right hkl]
    have ha : lab (A q.1) (B q.1) k q.2.1 ∈ ({u, -1 - u} : Finset (ZMod M)) := by
      simpa using eq_of_rep hk
    have hb : lab (A q.1) (B q.1) l q.2.1 ∈ ({v, -1 - v} : Finset (ZMod M)) := by
      simpa using eq_of_rep hl
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs <;> norm_num) ha)
    refine le_trans ?_ (Finset.single_le_sum (fun b _ => by split_ifs <;> norm_num) hb)
    simp
  all_goals
    simp only [mul_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hnn k l

end Edges

end CubeTiling
