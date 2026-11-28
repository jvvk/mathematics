import LeanProofs.Slit236.Walks

/-!
# Stanley's Problems 236–237: putting letters back into gaps (Lemma 6, reinsertion and pair splitting)

A word over `β ⊕ γ` is its two subwords `lefts u`, `rights u` together with the positions of the letters of the first
kind. **`shuffle_sum`**: summing `F(lefts u) G(rights u)` over words of length `m` with `a` letters of the first kind
gives `C(m, a) (∑ F) (∑ G)`; **`shuffle_sum_head`** is the version for words whose first letter is of the first kind
(the marked vertical step of Lemma 6), with `C(m-1, a-1)`. `card_count_true`: words in two letters of length `h` with
`j` letters `true` number `C(h, j)`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

section AWsum

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma AW_succ_eq (m : ℕ) : AW X (m + 1) = ((univ : Finset X) ×ˢ AW X m).image fun p => p.1 :: p.2 := by
  ext u
  simp only [mem_AW, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · intro h
    cases u with
    | nil => simp at h
    | cons x u => exact ⟨x, u, by simpa using h, rfl⟩
  · rintro ⟨x, u, h, rfl⟩; simp [h]

lemma sum_AW_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (H : List X → M) :
    ∑ u ∈ AW X (m + 1), H u = ∑ x : X, ∑ u ∈ AW X m, H (x :: u) := by
  rw [AW_succ_eq, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), Finset.sum_product]

lemma sum_AW_zero {M : Type*} [AddCommMonoid M] (H : List X → M) : ∑ u ∈ AW X 0, H u = H [] := by
  have : AW X 0 = {[]} := by ext u; simp [mem_AW]
  rw [this, Finset.sum_singleton]

end AWsum

section Shuffle

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The subword of letters of the first kind. -/
def lefts (u : List (β ⊕ γ)) : List β := u.filterMap Sum.getLeft?

/-- The subword of letters of the second kind. -/
def rights (u : List (β ⊕ γ)) : List γ := u.filterMap Sum.getRight?

@[simp] lemma lefts_nil : lefts ([] : List (β ⊕ γ)) = [] := rfl
@[simp] lemma rights_nil : rights ([] : List (β ⊕ γ)) = [] := rfl
@[simp] lemma lefts_inl (b : β) (u : List (β ⊕ γ)) : lefts (Sum.inl b :: u) = b :: lefts u := rfl
@[simp] lemma lefts_inr (c : γ) (u : List (β ⊕ γ)) : lefts (Sum.inr c :: u) = lefts u := rfl
@[simp] lemma rights_inl (b : β) (u : List (β ⊕ γ)) : rights (Sum.inl b :: u) = rights u := rfl
@[simp] lemma rights_inr (c : γ) (u : List (β ⊕ γ)) : rights (Sum.inr c :: u) = c :: rights u := rfl

/-- **Shuffle count**: words with `a` letters of the first kind. -/
theorem shuffle_sum (m : ℕ) : ∀ (a : ℕ) (F : List β → ℚ) (G : List γ → ℚ),
    ∑ u ∈ (AW (β ⊕ γ) m).filter (fun u => (lefts u).length = a), F (lefts u) * G (rights u) =
      (m.choose a : ℚ) * (∑ b ∈ AW β a, F b) * ∑ c ∈ AW γ (m - a), G c := by
  induction m with
  | zero =>
    intro a F G
    rw [Finset.sum_filter, sum_AW_zero]
    rcases a with _ | a
    · simp [sum_AW_zero]
    · simp
  | succ m ih =>
    intro a F G
    rw [Finset.sum_filter, sum_AW_succ, Fintype.sum_sum_type]
    have hr : ∀ c : γ, (∑ u ∈ AW (β ⊕ γ) m, if (lefts (Sum.inr c :: u)).length = a then
        F (lefts (Sum.inr c :: u)) * G (rights (Sum.inr c :: u)) else 0) =
        (m.choose a : ℚ) * (∑ b ∈ AW β a, F b) * ∑ c' ∈ AW γ (m - a), G (c :: c') := by
      intro c; rw [← Finset.sum_filter]; exact ih a F (fun c' => G (c :: c'))
    rw [Finset.sum_congr rfl fun c _ => hr c]
    rcases a with _ | a
    · have hl : ∀ b : β, (∑ u ∈ AW (β ⊕ γ) m, if (lefts (Sum.inl b :: u)).length = 0 then
          F (lefts (Sum.inl b :: u)) * G (rights (Sum.inl b :: u)) else 0) = 0 := by
        intro b; exact Finset.sum_eq_zero fun u _ => if_neg (by simp)
      rw [Finset.sum_congr rfl fun b _ => hl b, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
        ← sum_AW_succ (m := m - 0) G]
      simp
    · have hl : ∀ b : β, (∑ u ∈ AW (β ⊕ γ) m, if (lefts (Sum.inl b :: u)).length = a + 1 then
          F (lefts (Sum.inl b :: u)) * G (rights (Sum.inl b :: u)) else 0) =
          (m.choose a : ℚ) * (∑ b' ∈ AW β a, F (b :: b')) * ∑ c ∈ AW γ (m - a), G c := by
        intro b
        rw [← ih a (fun b' => F (b :: b')) G, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [lefts_inl, rights_inl, List.length_cons, add_left_inj]
      rw [Finset.sum_congr rfl fun b _ => hl b]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← sum_AW_succ, ← Finset.mul_sum]
      rw [show m + 1 - (a + 1) = m - a by omega, Nat.choose_succ_succ, Nat.cast_add]
      by_cases ha : a + 1 ≤ m
      · rw [← sum_AW_succ (m := m - (a + 1)) G, show m - (a + 1) + 1 = m - a by omega]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < a + 1)]; ring

/-- **Shuffle count, first letter of the first kind.** -/
theorem shuffle_sum_head (m a : ℕ) (F : List β → ℚ) (G : List γ → ℚ) :
    ∑ u ∈ (AW (β ⊕ γ) (m + 1)).filter (fun u => (u[0]?).any Sum.isLeft ∧ (lefts u).length = a + 1),
        F (lefts u) * G (rights u) =
      (m.choose a : ℚ) * (∑ b ∈ AW β (a + 1), F b) * ∑ c ∈ AW γ (m - a), G c := by
  rw [Finset.sum_filter, sum_AW_succ, Fintype.sum_sum_type]
  have hr : ∀ c : γ, (∑ u ∈ AW (β ⊕ γ) m, if ((Sum.inr c :: u)[0]?).any Sum.isLeft ∧
      (lefts (Sum.inr c :: u)).length = a + 1 then F (lefts (Sum.inr c :: u)) * G (rights (Sum.inr c :: u))
      else 0) = 0 := by
    intro c; exact Finset.sum_eq_zero fun u _ => if_neg (by simp)
  have hl : ∀ b : β, (∑ u ∈ AW (β ⊕ γ) m, if ((Sum.inl b :: u)[0]?).any Sum.isLeft ∧
      (lefts (Sum.inl b :: u)).length = a + 1 then F (lefts (Sum.inl b :: u)) * G (rights (Sum.inl b :: u))
      else 0) = (m.choose a : ℚ) * (∑ b' ∈ AW β a, F (b :: b')) * ∑ c ∈ AW γ (m - a), G c := by
    intro b
    rw [← shuffle_sum m a (fun b' => F (b :: b')) G, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [lefts_inl, rights_inl, List.length_cons, add_left_inj, List.getElem?_cons_zero,
      Option.any_some, Sum.isLeft_inl, true_and]
  rw [Finset.sum_congr rfl fun c _ => hr c, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl fun b _ => hl b, ← Finset.sum_mul, ← Finset.mul_sum, ← sum_AW_succ]

end Shuffle

/-- Words in two letters of length `h` with `j` letters `true`. -/
theorem card_count_true (h : ℕ) : ∀ j : ℕ,
    ((AW Bool h).filter fun c => c.count true = j).card = h.choose j := by
  induction h with
  | zero => intro j; rcases j with _ | j <;> simp [AW, listsOver, Finset.filter_singleton]
  | succ h ih =>
    intro j
    rw [Finset.card_filter, sum_AW_succ, Fintype.sum_bool]
    simp only [List.count_cons_self, List.count_cons, beq_iff_eq, reduceCtorEq, ite_false, add_zero]
    rw [← Finset.card_filter, ← Finset.card_filter, ih]
    rcases j with _ | j
    · simp
    · simp only [add_left_inj]; rw [ih, Nat.choose_succ_succ, add_comm]

end Slit236
