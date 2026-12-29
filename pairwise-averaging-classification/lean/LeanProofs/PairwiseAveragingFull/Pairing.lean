import LeanProofs.PairwiseAveragingFull.Basic

/-!
# Pairwise averaging: the pairing lemma

Positions are `(β × Bool) ⊕ γ`: pairs `(i, false), (i, true)` for `i : β` and singletons `u : γ` (the report uses
`γ` empty for even lengths and one point for odd lengths). The *outputs* of a list `y` are its pair sums and twice
its singletons, which are the entries after averaging every pair, multiplied by two.

**Pairing lemma** (report, "Arranging the pairs"). Let `P` be a set of odd primes such that `y` is nonconstant modulo
each of them, with `#P < #β`, and `#β + #γ ≥ 4` as soon as `#P ≥ 2`. Then some permutation of the positions makes
the outputs nonconstant modulo every prime of `P`.

The proof is the report's: a bad prime `p` has a pair with two residues; exchanging a member of it with a member of
pair `j` of another residue makes `p` good; a good prime `q` is spoilt by at most one partner `j`, because an output
untouched by both exchanges fixes the common residue. The report's case split (odd length, even length with
`k ≥ 4`, `k ≤ 3`) is replaced by the hypothesis `#β + #γ ≥ 4` when two primes are present: two odd primes force
length at least 15.
-/

namespace PairwiseAveragingFull

open Finset

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Pair sums and twice the singletons. -/
def out (y : (β × Bool) ⊕ γ → ℤ) : β ⊕ γ → ℤ
  | .inl i => y (.inl (i, false)) + y (.inl (i, true))
  | .inr u => 2 * y (.inr u)

/-- All values are congruent modulo `p`. -/
def Cong {τ : Type*} (p : ℕ) (f : τ → ℤ) : Prop := ∀ a b, (f a : ZMod p) = f b

open Classical in
/-- The primes of `P` modulo which the outputs are constant. -/
noncomputable def bad (P : Finset ℕ) (y : (β × Bool) ⊕ γ → ℤ) : Finset ℕ :=
  P.filter fun p => Cong p (out y)

theorem cong_comp {τ : Type*} (p : ℕ) (f : τ → ℤ) (π : Equiv.Perm τ) : Cong p (f ∘ π) ↔ Cong p f := by
  constructor
  · intro h a b
    have := h (π.symm a) (π.symm b)
    simpa using this
  · intro h a b
    exact h _ _

theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

/-- A bad prime has a pair with two different residues. -/
theorem exists_split_pair {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {y : (β × Bool) ⊕ γ → ℤ}
    (hy : ¬ Cong p y) (hb : Cong p (out y)) :
    ∃ i, (y (.inl (i, false)) : ZMod p) ≠ y (.inl (i, true)) := by
  haveI := Fact.mk hp
  by_contra hall
  push Not at hall
  apply hy
  have key : ∀ a, 2 * (y a : ZMod p) = (out y (match a with | .inl q => .inl q.1 | .inr u => .inr u) : ℤ) := by
    rintro (⟨i, b⟩ | u)
    · have := hall i
      cases b <;> simp [out] <;> rw [this] <;> ring
    · simp [out]
  intro a b
  have := (key a).trans ((hb _ _).trans (key b).symm)
  exact mul_left_cancel₀ (two_ne_zero_zmod hp h2) this

section Swap

variable (y : (β × Bool) ⊕ γ → ℤ) {i j : β} (hij : i ≠ j) (c c' : Bool)
include hij

theorem out_swap_left :
    out (y ∘ Equiv.swap (.inl (i, c)) (.inl (j, c'))) (.inl i) =
      out y (.inl i) - y (.inl (i, c)) + y (.inl (j, c')) := by
  cases c <;> cases c' <;> simp [out, Equiv.swap_apply_def, hij] <;> ring

theorem out_swap_right :
    out (y ∘ Equiv.swap (.inl (i, c)) (.inl (j, c'))) (.inl j) =
      out y (.inl j) - y (.inl (j, c')) + y (.inl (i, c)) := by
  cases c <;> cases c' <;> simp [out, Equiv.swap_apply_def, hij, Ne.symm hij] <;> ring

theorem out_swap_other {o : β ⊕ γ} (ho1 : o ≠ .inl i) (ho2 : o ≠ .inl j) :
    out (y ∘ Equiv.swap (.inl (i, c)) (.inl (j, c'))) o = out y o := by
  rcases o with l | u
  · have h1 : l ≠ i := fun h => ho1 (by rw [h])
    have h2 : l ≠ j := fun h => ho2 (by rw [h])
    simp [out, Equiv.swap_apply_def, h1, h2]
  · simp [out, Equiv.swap_apply_def]

end Swap

/-- One exchange step lowers the number of bad primes. -/
theorem pairing_step (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hcard : P.card < Fintype.card β)
    (h4 : 2 ≤ P.card → 4 ≤ Fintype.card β + Fintype.card γ) (y : (β × Bool) ⊕ γ → ℤ)
    (hy : ∀ p ∈ P, ¬ Cong p y) {p : ℕ} (hp : p ∈ bad P y) :
    ∃ τ : Equiv.Perm ((β × Bool) ⊕ γ), (bad P (y ∘ τ)).card < (bad P y).card := by
  classical
  obtain ⟨hpP, hpC⟩ := mem_filter.mp hp
  obtain ⟨hpp, hp2⟩ := hP p hpP
  haveI := Fact.mk hpp
  obtain ⟨i, hi⟩ := exists_split_pair hpp hp2 (hy p hpP) hpC
  -- the member of pair `i` exchanged with `(j, false)`
  let c : β → Bool := fun j => if (y (.inl (i, false)) : ZMod p) ≠ y (.inl (j, false)) then false else true
  let τ : β → Equiv.Perm ((β × Bool) ⊕ γ) := fun j => Equiv.swap (.inl (i, c j)) (.inl (j, false))
  have huv : ∀ j, (y (.inl (i, c j)) : ZMod p) ≠ y (.inl (j, false)) := by
    intro j
    by_cases h : (y (.inl (i, false)) : ZMod p) ≠ y (.inl (j, false))
    · simp only [c, h, ne_eq, not_false_eq_true, ite_true]
    · simp only [c, h, ite_false]
      push Not at h
      rw [← h]; exact Ne.symm hi
  -- the exchange with any partner makes `p` good
  have hgood : ∀ j, j ≠ i → p ∉ bad P (y ∘ τ j) := by
    intro j hj hpj
    have hC := (mem_filter.mp hpj).2 (.inl i) (.inl j)
    rw [out_swap_left y (Ne.symm hj), out_swap_right y (Ne.symm hj)] at hC
    have hC0 := hpC (.inl i) (.inl j)
    push_cast at hC
    apply huv j
    apply mul_left_cancel₀ (two_ne_zero_zmod hpp hp2)
    linear_combination (-1 : ZMod p) * hC + hC0
  -- a good prime is spoilt by at most one partner
  have hq : ∀ q ∈ P, q ∉ bad P y → ∀ j₁ j₂, j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ →
      (∃ o : β ⊕ γ, o ≠ .inl i ∧ o ≠ .inl j₁ ∧ o ≠ .inl j₂) →
      q ∈ bad P (y ∘ τ j₁) → q ∈ bad P (y ∘ τ j₂) → False := by
    intro q hqP hqb j₁ j₂ hj₁ hj₂ h12 ⟨o, ho1, ho2, ho3⟩ hb1 hb2
    have C1 := (mem_filter.mp hb1).2
    have C2 := (mem_filter.mp hb2).2
    apply hqb
    refine mem_filter.mpr ⟨hqP, ?_⟩
    have o1 := out_swap_other y (Ne.symm hj₁) (c j₁) false ho1 ho2
    have o2 := out_swap_other y (Ne.symm hj₂) (c j₂) false ho1 ho3
    -- every output is congruent to the output at `o`
    have hall : ∀ a, (out y a : ZMod q) = out y o := by
      intro a
      by_cases ha1 : a = .inl i
      · have s1 := out_swap_left y (Ne.symm hj₁) (c j₁) false
        have s2 := out_swap_right y (Ne.symm hj₁) (c j₁) false
        have e1 := C1 (.inl i) o
        have e2 := C1 (.inl j₁) o
        have e3 := C2 (.inl j₁) o
        have o3 := out_swap_other y (Ne.symm hj₂) (c j₂) false (o := .inl j₁)
          (by simpa using hj₁) (by simp [h12])
        rw [s1] at e1; rw [s2] at e2; rw [o3] at e3
        rw [o1] at e1 e2; rw [o2] at e3
        subst ha1
        push_cast at e1 e2 e3
        linear_combination e1 + e2 - e3
      · by_cases ha2 : a = .inl j₁
        · have e3 := C2 a o
          have o3 := out_swap_other y (Ne.symm hj₂) (c j₂) false (o := a)
            (by rw [ha2]; simpa using hj₁) (by rw [ha2]; simp [h12])
          rw [o3, o2] at e3
          exact e3
        · have e1 := C1 a o
          rw [out_swap_other y (Ne.symm hj₁) _ _ ha1 ha2, o1] at e1
          exact e1
    intro a b
    rw [hall a, hall b]
  -- counting: some partner spoils no good prime
  have hex : ∃ j, j ≠ i ∧ bad P (y ∘ τ j) ⊆ (bad P y).erase p := by
    by_contra hne
    push Not at hne
    have hsel : ∀ j, ∃ q, j ≠ i → q ∈ bad P (y ∘ τ j) ∧ q ∉ bad P y := by
      intro j
      by_cases hj : j = i
      · exact ⟨0, fun h => absurd hj h⟩
      · obtain ⟨q, hq1, hq2⟩ := not_subset.mp (hne j hj)
        refine ⟨q, fun _ => ⟨hq1, fun h => hq2 (mem_erase.mpr ⟨?_, h⟩)⟩⟩
        rintro rfl
        exact hgood j hj hq1
    choose f hf using hsel
    have hmaps : Set.MapsTo f (univ.erase i : Finset β) (P \ bad P y : Finset ℕ) := by
      intro j hj
      have hj' : j ≠ i := ne_of_mem_erase hj
      obtain ⟨h1, h2⟩ := hf j hj'
      exact mem_sdiff.mpr ⟨(mem_filter.mp h1).1, h2⟩
    have hle : (univ.erase i).card ≤ (P \ bad P y).card := by
      rcases (univ.erase i).eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
      · rw [he]; exact Nat.zero_le _
      have hj₀' : j₀ ≠ i := ne_of_mem_erase hj₀
      have hP2 : 2 ≤ P.card := by
        have hfj := hmaps hj₀
        have hne' : f j₀ ≠ p := fun h => (mem_sdiff.mp hfj).2 (h ▸ hp)
        have : ({p, f j₀} : Finset ℕ) ⊆ P := by
          intro r hr
          rcases mem_insert.mp hr with rfl | hr
          · exact hpP
          · rw [mem_singleton.mp hr]; exact (mem_sdiff.mp hfj).1
        have := card_le_card this
        rwa [card_pair (Ne.symm hne')] at this
      have h4' := h4 hP2
      refine card_le_card_of_injOn f hmaps ?_
      intro j₁ hj₁ j₂ hj₂ hfeq
      by_contra h12
      have hj₁' : j₁ ≠ i := ne_of_mem_erase hj₁
      have hj₂' : j₂ ≠ i := ne_of_mem_erase hj₂
      have ho : ∃ o : β ⊕ γ, o ≠ .inl i ∧ o ≠ .inl j₁ ∧ o ≠ .inl j₂ := by
        have hlt : ({.inl i, .inl j₁, .inl j₂} : Finset (β ⊕ γ)).card < (univ : Finset (β ⊕ γ)).card := by
          rw [card_univ, Fintype.card_sum]
          have := card_le_three (a := (Sum.inl i : β ⊕ γ)) (b := .inl j₁) (c := .inl j₂)
          omega
        obtain ⟨o, -, ho⟩ := exists_mem_notMem_of_card_lt_card hlt
        simp only [mem_insert, mem_singleton, not_or] at ho
        exact ⟨o, ho.1, ho.2.1, ho.2.2⟩
      obtain ⟨h1, h2⟩ := hf j₁ hj₁'
      obtain ⟨h1', -⟩ := hf j₂ hj₂'
      rw [← hfeq] at h1'
      exact hq (f j₁) (mem_filter.mp h1).1 h2 j₁ j₂ hj₁' hj₂' h12 ho h1 h1'
    have hsd : (P \ bad P y).card = P.card - (bad P y).card :=
      card_sdiff_of_subset (filter_subset _ _)
    have hpos : 1 ≤ (bad P y).card := card_pos.mpr ⟨p, hp⟩
    have hbP : (bad P y).card ≤ P.card := card_le_card (filter_subset _ _)
    rw [card_erase_of_mem (mem_univ i), card_univ] at hle
    omega
  obtain ⟨j, -, hsub⟩ := hex
  refine ⟨τ j, lt_of_le_of_lt (card_le_card hsub) ?_⟩
  rw [card_erase_of_mem hp]
  have := card_pos.mpr ⟨p, hp⟩
  omega

/-- **Pairing lemma.** Some permutation of the positions makes the outputs nonconstant modulo every prime of `P`. -/
theorem pairing (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hcard : P.card < Fintype.card β)
    (h4 : 2 ≤ P.card → 4 ≤ Fintype.card β + Fintype.card γ) (y : (β × Bool) ⊕ γ → ℤ)
    (hy : ∀ p ∈ P, ¬ Cong p y) :
    ∃ π : Equiv.Perm ((β × Bool) ⊕ γ), ∀ p ∈ P, ¬ Cong p (out (y ∘ π)) := by
  classical
  suffices H : ∀ m (y : (β × Bool) ⊕ γ → ℤ), (bad P y).card = m → (∀ p ∈ P, ¬ Cong p y) →
      ∃ π : Equiv.Perm ((β × Bool) ⊕ γ), ∀ p ∈ P, ¬ Cong p (out (y ∘ π)) from H _ y rfl hy
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro y hm hy
  rcases (bad P y).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · refine ⟨1, fun p hp hc => ?_⟩
    have : p ∈ bad P y := mem_filter.mpr ⟨hp, by simpa using hc⟩
    rw [he] at this
    exact absurd this (notMem_empty p)
  · obtain ⟨τ, hτ⟩ := pairing_step P hP hcard h4 y hy hp
    have hy' : ∀ p ∈ P, ¬ Cong p (y ∘ τ) := fun p hp => by rw [cong_comp]; exact hy p hp
    obtain ⟨π, hπ⟩ := ih _ (hm ▸ hτ) (y ∘ τ) rfl hy'
    exact ⟨τ * π, fun p hp => by simpa [Function.comp_assoc] using hπ p hp⟩

/-! ### Counting odd prime factors -/

/-- `3 ^ #P ≤ N` for a set `P` of odd primes dividing `N ≠ 0`. -/
theorem three_pow_card_le {P : Finset ℕ} {N : ℕ} (hN : N ≠ 0) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdvd : ∀ p ∈ P, p ∣ N) : 3 ^ P.card ≤ N := by
  have h1 : ∏ p ∈ P, p ∣ N :=
    Finset.prod_primes_dvd N (fun p hp => (hP p hp).1.prime) hdvd
  have h2 : 3 ^ P.card ≤ ∏ p ∈ P, p := by
    have := Finset.pow_card_le_prod P (fun p => p) 3 (fun p hp => by
      have := (hP p hp).1.two_le
      have : p ≠ 2 := (hP p hp).2
      omega)
    simpa using this
  exact h2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h1)

end PairwiseAveragingFull
