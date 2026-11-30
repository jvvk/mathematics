import LeanProofs.Averaging373175.Basic

/-!
# MO 373175: constructions for L (PROOF.md §4)

Each construction averages a fixed family of disjoint pairs `(a, g a)`, `a ∈ {1, ..., j}`, of
original elements. The pairs use distinct original copies, so every pair is present when it is
used, in any order (`pairs_reach`). The three cases:

* `n = 2m+1` (Hopkins): pairs `(a, n+1-a)`, `a = 1..m`; everything ends at `m+1`.
* `n = 4k+2`: pairs `(a, 4k+2-a)`, `a = 1..2k`; ends at `2k+1` and `4k+2`.
* `n = 4k`: pairs `(2k-2i, 2k+2+2i)` (midpoint `2k+1`) and `(2k-1-2i, 2k+1+2i)` (midpoint `2k`),
  `i = 0..k-1`; written as `a ↦ 4k+2-a` for even `a ≤ 2k` and `a ↦ 4k-a` for odd `a < 2k`.
  Ends at `2k` and `2k+1`.
-/

namespace Averaging373175

open Finset

/-- A move on `a ::ₘ b ::ₘ R`. -/
lemma Step.of_cons {a b : ℤ} (R : Multiset ℤ) (hab : a ≠ b) (hp : a % 2 = b % 2) :
    Step (a ::ₘ b ::ₘ R) ((a + b) / 2 ::ₘ (a + b) / 2 ::ₘ R) := by
  refine ⟨a, b, by simp, by simp, hab, hp, ?_⟩
  rw [Multiset.erase_cons_head, Multiset.erase_cons_head]

/-- PROOF.md §4: averaging the disjoint pairs `(a, g a)`, `a ∈ A`, one after another, is legal:
the pairs are disjoint sub-multisets of the state, untouched until used. -/
lemma pairs_reach (g : ℤ → ℤ) (A : Finset ℤ) (hA : ∀ a ∈ A, a ≠ g a ∧ a % 2 = g a % 2)
    (R : Multiset ℤ) :
    Reach A.card (R + A.val + A.val.map g)
      (R + A.val.map (fun a => (a + g a) / 2) + A.val.map (fun a => (a + g a) / 2)) := by
  induction A using Finset.induction_on generalizing R with
  | empty => simpa using Reach.refl R
  | insert a A ha ih =>
    have hA' : ∀ x ∈ A, x ≠ g x ∧ x % 2 = g x % 2 := fun x hx => hA x (mem_insert_of_mem hx)
    obtain ⟨h1, h2⟩ := hA a (mem_insert_self a A)
    rw [insert_val_of_notMem ha, card_insert_of_notMem ha]
    have e1 : R + a ::ₘ A.val + (a ::ₘ A.val).map g =
        a ::ₘ g a ::ₘ (R + A.val + A.val.map g) := by
      simp only [Multiset.map_cons, Multiset.add_cons, Multiset.cons_add]
      rw [Multiset.cons_swap]
    have e2 : R + (a ::ₘ A.val).map (fun a => (a + g a) / 2) +
        (a ::ₘ A.val).map (fun a => (a + g a) / 2) =
        ((a + g a) / 2 ::ₘ (a + g a) / 2 ::ₘ R) + A.val.map (fun a => (a + g a) / 2) +
        A.val.map (fun a => (a + g a) / 2) := by
      simp only [Multiset.map_cons, Multiset.add_cons, Multiset.cons_add]
    rw [e1, e2]
    refine Reach.step (Step.of_cons _ h1 h2) ?_
    have := ih hA' ((a + g a) / 2 ::ₘ (a + g a) / 2 ::ₘ R)
    simpa only [Multiset.cons_add] using this

lemma val_union {s t : Finset ℤ} (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← disjUnion_eq_union s t h]; rfl

/-- A state whose values are among `p, q` of opposite parity (or all equal to `p`) is terminal. -/
lemma terminal_of_two {M : Multiset ℤ} {p q : ℤ} (hpq : p = q ∨ p % 2 ≠ q % 2)
    (h : ∀ x ∈ M, x = p ∨ x = q) : Terminal M := by
  intro a ha b hb hab
  rcases h a ha with rfl | rfl <;> rcases h b hb with rfl | rfl <;> omega

/-- PROOF.md §4, `n = 2m+1` (Hopkins): `m` moves, ending at the constant state `m+1`. -/
theorem min_odd (m : ℕ) : ∃ M, Reach m (M0 (2 * m + 1)) M ∧ Terminal M := by
  set g : ℤ → ℤ := fun a => 2 * m + 2 - a
  have hg : ∀ a ∈ Icc (1 : ℤ) m, a ≠ g a ∧ a % 2 = g a % 2 := by
    intro a ha; simp only [mem_Icc, g] at ha ⊢; omega
  have himg : (Icc (1 : ℤ) m).val.map g = (Icc ((m : ℤ) + 2) (2 * m + 1)).val := by
    rw [← image_val_of_injOn (fun x _ y _ h => by simp only [g] at h; omega)]
    congr 1; ext y; simp only [mem_image, mem_Icc, g]
    exact ⟨by rintro ⟨a, ha, rfl⟩; omega, fun h => ⟨2 * m + 2 - y, by omega, by omega⟩⟩
  have hM0 : M0 (2 * m + 1) =
      {((m : ℤ) + 1)} + (Icc (1 : ℤ) m).val + (Icc (1 : ℤ) m).val.map g := by
    rw [himg, M0, ← singleton_val, ← val_union, ← val_union]
    · congr 1; ext x; simp only [mem_union, mem_singleton, mem_Icc]; push_cast; omega
    · rw [disjoint_left]; intro x hx; simp only [mem_union, mem_singleton, mem_Icc] at hx ⊢; omega
    · rw [disjoint_left]; intro x hx; simp only [mem_singleton, mem_Icc] at hx ⊢; omega
  have hr := pairs_reach g _ hg {((m : ℤ) + 1)}
  rw [← hM0, Int.card_Icc, show ((m : ℤ) + 1 - 1).toNat = m by omega] at hr
  refine ⟨_, hr, ?_⟩
  · apply terminal_of_two (p := (m : ℤ) + 1) (q := (m : ℤ) + 1) (Or.inl rfl)
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Finset.mem_val,
      mem_Icc, g] at hx
    rcases hx with (rfl | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

/-- PROOF.md §4, `n = 4k+2`: `2k` moves, ending at `2k+1` and `4k+2`. -/
theorem min_4k2 (k : ℕ) : ∃ M, Reach (2 * k) (M0 (4 * k + 2)) M ∧ Terminal M := by
  set g : ℤ → ℤ := fun a => 4 * k + 2 - a
  have hg : ∀ a ∈ Icc (1 : ℤ) (2 * k), a ≠ g a ∧ a % 2 = g a % 2 := by
    intro a ha; simp only [mem_Icc, g] at ha ⊢; omega
  have himg : (Icc (1 : ℤ) (2 * k)).val.map g = (Icc (2 * (k : ℤ) + 2) (4 * k + 1)).val := by
    rw [← image_val_of_injOn (fun x _ y _ h => by simp only [g] at h; omega)]
    congr 1; ext y; simp only [mem_image, mem_Icc, g]
    exact ⟨by rintro ⟨a, ha, rfl⟩; omega, fun h => ⟨4 * k + 2 - y, by omega, by omega⟩⟩
  have hM0 : M0 (4 * k + 2) = ({2 * (k : ℤ) + 1, 4 * (k : ℤ) + 2} : Finset ℤ).val +
      (Icc (1 : ℤ) (2 * k)).val + (Icc (1 : ℤ) (2 * k)).val.map g := by
    rw [himg, M0, ← val_union, ← val_union]
    · congr 1; ext x; simp only [mem_union, mem_insert, mem_singleton, mem_Icc]; push_cast; omega
    · rw [disjoint_left]; intro x hx
      simp only [mem_union, mem_insert, mem_singleton, mem_Icc] at hx ⊢; omega
    · rw [disjoint_left]; intro x hx; simp only [mem_insert, mem_singleton, mem_Icc] at hx ⊢; omega
  have hr := pairs_reach g _ hg ({2 * (k : ℤ) + 1, 4 * (k : ℤ) + 2} : Finset ℤ).val
  rw [← hM0, Int.card_Icc, show (2 * (k : ℤ) + 1 - 1).toNat = 2 * k by omega] at hr
  refine ⟨_, hr, ?_⟩
  · apply terminal_of_two (p := 2 * (k : ℤ) + 1) (q := 4 * k + 2) (Or.inr (by omega))
    intro x hx
    simp only [Multiset.mem_add, Finset.mem_val, mem_insert, mem_singleton, Multiset.mem_map,
      mem_Icc, g] at hx
    rcases hx with ((rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;> omega

/-- PROOF.md §4, `n = 4k`: `2k` moves, ending at `2k` and `2k+1`. -/
theorem min_4k (k : ℕ) : ∃ M, Reach (2 * k) (M0 (4 * k)) M ∧ Terminal M := by
  set g : ℤ → ℤ := fun a => if a % 2 = 0 then 4 * k + 2 - a else 4 * k - a
  have hg : ∀ a ∈ Icc (1 : ℤ) (2 * k), a ≠ g a ∧ a % 2 = g a % 2 := by
    intro a ha; simp only [mem_Icc, g] at ha ⊢; split_ifs <;> omega
  have himg : (Icc (1 : ℤ) (2 * k)).val.map g = (Icc (2 * (k : ℤ) + 1) (4 * k)).val := by
    rw [← image_val_of_injOn (fun x _ y _ h => by simp only [g] at h; split_ifs at h <;> omega)]
    congr 1; ext y; simp only [mem_image, mem_Icc, g]
    refine ⟨by rintro ⟨a, ha, rfl⟩; split_ifs <;> omega, fun h => ?_⟩
    by_cases hy : y % 2 = 0
    · exact ⟨4 * k + 2 - y, by omega, by split_ifs <;> omega⟩
    · exact ⟨4 * k - y, by omega, by split_ifs <;> omega⟩
  have hM0 : M0 (4 * k) = 0 + (Icc (1 : ℤ) (2 * k)).val + (Icc (1 : ℤ) (2 * k)).val.map g := by
    rw [himg, M0, zero_add, ← val_union]
    · congr 1; ext x; simp only [mem_union, mem_Icc]; push_cast; omega
    · rw [disjoint_left]; intro x hx; simp only [mem_Icc] at hx ⊢; omega
  have hr := pairs_reach g _ hg 0
  rw [← hM0, Int.card_Icc, show (2 * (k : ℤ) + 1 - 1).toNat = 2 * k by omega] at hr
  refine ⟨_, hr, ?_⟩
  · apply terminal_of_two (p := 2 * (k : ℤ)) (q := 2 * k + 1) (Or.inr (by omega))
    intro x hx
    simp only [zero_add, Multiset.mem_add, Multiset.mem_map, Finset.mem_val, mem_Icc, g] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> split_ifs <;> omega

/-- **Constructions for L (PROOF.md §4).** For every `n` there is a complete sequence of exactly
`L(n)` moves from `{1, ..., n}`. -/
theorem min_attained (n : ℕ) : ∃ M, Reach (L n) (M0 n) M ∧ Terminal M := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + n % 4 := ⟨n / 4, by omega⟩
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 4
  · have hL : L n = 2 * q := by unfold L; split_ifs <;> omega
    rw [hL, hq, add_zero]; exact min_4k q
  · have hL : L n = 2 * q := by unfold L; split_ifs <;> omega
    rw [hL, show n = 2 * (2 * q) + 1 by omega]; exact min_odd _
  · have hL : L n = 2 * q := by unfold L; split_ifs <;> omega
    rw [hL, hq]; exact min_4k2 q
  · have hL : L n = 2 * q + 1 := by unfold L; split_ifs <;> omega
    rw [hL, show n = 2 * (2 * q + 1) + 1 by omega]; exact min_odd _

end Averaging373175
