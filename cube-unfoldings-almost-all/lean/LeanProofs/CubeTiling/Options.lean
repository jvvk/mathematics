import LeanProofs.CubeTiling.Regular

/-!
# The options of a group (Section 7, definitions)

A group with parameters `A`, `B` is labelled by `x`, `y = A - x`, `p`, `q = x + B - p`. An option is a
pair `(x, p)` such that the four labels lie in distinct slots of the set with indicator `I`.
Two symmetries reduce the case checks: exchanging `p` and `q`, and exchanging `x` and `y`, which
after reflecting `p` and `q` replaces `B` by `-2 - A - B`.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M : ℕ} [NeZero M]

/-- Two labels lie in the same slot. -/
def Same (u v : ZMod M) : Prop := u = v ∨ u = -1 - v

instance (u v : ZMod M) : Decidable (Same u v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The four labels of a group: roles `0,1,2,3` are `x,y,p,q`. -/
def lab (A B : ZMod M) (k : Fin 4) (o : ZMod M × ZMod M) : ZMod M :=
  ![o.1, A - o.1, o.2, o.1 + B - o.2] k

/-- The options of a group. -/
noncomputable def opts (I : ZMod M → ℝ) (A B : ZMod M) : Finset (ZMod M × ZMod M) := by
  classical
  exact univ.filter fun o => (∀ k, I (lab A B k o) = 1) ∧
    ∀ k l, k ≠ l → ¬ Same (lab A B k o) (lab A B l o)

theorem mem_opts {I : ZMod M → ℝ} {A B : ZMod M} {o : ZMod M × ZMod M} :
    o ∈ opts I A B ↔ (∀ k, I (lab A B k o) = 1) ∧
      ∀ k l, k ≠ l → ¬ Same (lab A B k o) (lab A B l o) := by
  classical
  simp [opts]

theorem same_reflect_left {u v : ZMod M} : Same (-1 - u) v ↔ Same u v := by
  unfold Same
  constructor <;> rintro (h | h)
  · right; rw [← h]; ring
  · left; linear_combination -h
  · right; rw [h]
  · left; rw [h]; ring

theorem same_reflect_right {u v : ZMod M} : Same u (-1 - v) ↔ Same u v := by
  unfold Same
  constructor <;> rintro (h | h)
  · right; exact h
  · left; rw [h]; ring
  · right; rw [h]; ring
  · left; exact h

theorem Same.comm {u v : ZMod M} (h : Same u v) : Same v u := by
  rcases h with h | h
  · left; exact h.symm
  · right; rw [h]; ring

/-- `2 w = c` has at most two solutions. -/
theorem card_two_mul (c : ZMod M) : #(univ.filter fun w : ZMod M => 2 * w = c) ≤ 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩ := Finset.two_lt_card_iff.1 hcon
  simp only [mem_filter, mem_univ, true_and] at hu hv hw
  have key : ∀ t : ZMod M, 2 * t = 0 → t ≠ 0 → 2 * t.val = M := by
    intro t ht h0
    have h4 : ((2 * t.val : ℕ) : ZMod M) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact ht
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h4
    have hlt := ZMod.val_lt t
    have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h => h0 ((ZMod.val_eq_zero t).1 h)
    have : k = 1 := by
      have hk2 : k < 2 := by
        by_contra hk3; push_neg at hk3
        have : M * 2 ≤ M * k := Nat.mul_le_mul_left _ hk3
        omega
      have hk0 : k ≠ 0 := by rintro rfl; omega
      omega
    rw [this, mul_one] at hk; exact hk
  have a1 := key (u - v) (by linear_combination hu - hv) (sub_ne_zero.2 h1)
  have a2 := key (u - w) (by linear_combination hu - hw) (sub_ne_zero.2 h2)
  have : u - v = u - w := ZMod.val_injective M (by omega)
  exact h3 (sub_right_injective this)

/-- Exchange of `p` and `q`. -/
def swapPQ (B : ZMod M) (o : ZMod M × ZMod M) : ZMod M × ZMod M := (o.1, o.1 + B - o.2)

/-- Exchange of `x` and `y`, with `p` reflected. -/
def swapXY (A : ZMod M) (o : ZMod M × ZMod M) : ZMod M × ZMod M := (A - o.1, -1 - o.2)

/-- The value of `B` after `swapXY`. -/
def dual (A B : ZMod M) : ZMod M := -2 - A - B

theorem lab_swapPQ (A B : ZMod M) (o : ZMod M × ZMod M) (k : Fin 4) :
    lab A B k (swapPQ B o) = lab A B (Equiv.swap 2 3 k) o := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · show o.1 + B - (o.1 + B - o.2) = o.2; ring

theorem lab_swapXY (A B : ZMod M) (o : ZMod M × ZMod M) (k : Fin 4) :
    lab A (dual A B) k (swapXY A o) =
      if k = 0 ∨ k = 1 then lab A B (Equiv.swap 0 1 k) o else -1 - lab A B k o := by
  fin_cases k
  · rfl
  · show A - (A - o.1) = o.1; ring
  · rfl
  · show (A - o.1) + (-2 - A - B) - (-1 - o.2) = -1 - (o.1 + B - o.2); ring

theorem swapPQ_invol (B : ZMod M) (o : ZMod M × ZMod M) : swapPQ B (swapPQ B o) = o := by
  ext <;> simp [swapPQ]

theorem swapXY_invol (A : ZMod M) (o : ZMod M × ZMod M) : swapXY A (swapXY A o) = o := by
  ext <;> simp [swapXY]

theorem dual_dual (A B : ZMod M) : dual A (dual A B) = B := by unfold dual; ring

theorem swapPQ_mem {I : ZMod M → ℝ} {A B : ZMod M} {o : ZMod M × ZMod M} (h : o ∈ opts I A B) :
    swapPQ B o ∈ opts I A B := by
  rw [mem_opts] at h ⊢
  simp only [lab_swapPQ]
  exact ⟨fun k => h.1 _, fun k l hkl => h.2 _ _ fun e => hkl ((Equiv.swap (2 : Fin 4) 3).injective e)⟩

theorem swapXY_mem {I : ZMod M → ℝ} (hI : ∀ z, I (-1 - z) = I z) {A B : ZMod M}
    {o : ZMod M × ZMod M} (h : o ∈ opts I A B) : swapXY A o ∈ opts I A (dual A B) := by
  rw [mem_opts] at h ⊢
  simp only [lab_swapXY]
  refine ⟨fun k => ?_, fun k l hkl => ?_⟩
  · split_ifs
    · exact h.1 _
    · rw [hI]; exact h.1 _
  · have h01 : ∀ k : Fin 4, k = 0 ∨ k = 1 → Equiv.swap (0 : Fin 4) 1 k = 0 ∨
        Equiv.swap (0 : Fin 4) 1 k = 1 := by decide
    split_ifs with a b b
    · exact h.2 _ _ fun e => hkl ((Equiv.swap (0 : Fin 4) 1).injective e)
    · rw [same_reflect_right]
      exact h.2 _ _ fun e => b (e ▸ h01 k a)
    · rw [same_reflect_left]
      exact h.2 _ _ fun e => a (e ▸ h01 l b)
    · rw [same_reflect_left, same_reflect_right]; exact h.2 _ _ hkl

/-- Sums over options are invariant under the exchange of `p` and `q`. -/
theorem sum_swapPQ (I : ZMod M → ℝ) (A B : ZMod M) (F : ZMod M × ZMod M → ℝ) :
    ∑ o ∈ opts I A B, F (swapPQ B o) = ∑ o ∈ opts I A B, F o :=
  Finset.sum_nbij' (swapPQ B) (swapPQ B) (fun _ h => swapPQ_mem h) (fun _ h => swapPQ_mem h)
    (fun o _ => swapPQ_invol B o) (fun o _ => swapPQ_invol B o) (fun _ _ => rfl)

/-- Sums over options transform into sums for the dual parameters. -/
theorem sum_swapXY {I : ZMod M → ℝ} (hI : ∀ z, I (-1 - z) = I z) (A B : ZMod M)
    (F : ZMod M × ZMod M → ℝ) :
    ∑ o ∈ opts I A B, F (swapXY A o) = ∑ o ∈ opts I A (dual A B), F o :=
  Finset.sum_nbij' (swapXY A) (swapXY A) (fun _ h => swapXY_mem hI h)
    (fun o h => by have := swapXY_mem hI h; rwa [dual_dual] at this)
    (fun o _ => swapXY_invol A o) (fun o _ => swapXY_invol A o) (fun _ _ => rfl)

end CubeTiling
