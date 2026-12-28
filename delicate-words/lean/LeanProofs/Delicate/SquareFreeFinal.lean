/-
# Square-free words are not very delicate, from the finite estimates

Short words are handled by exchanging the two least frequent letters.
-/
import LeanProofs.Delicate.SquareFreeMain

namespace Delicate.Ternary

open Finset

theorem SquareFree.map {x : Word} (h : SquareFree x) (σ : Equiv.Perm (Fin 3)) :
    SquareFree (x.map σ) := by
  intro u hu hs
  refine h (u.map σ.symm) (by simpa using hu) ?_
  have := hs.map σ.symm
  simpa [Function.comp_def] using this

theorem hammingDist_eq {n : ℕ} (v w : Fin n → Fin 3) :
    hammingDist v w = (univ.filter fun i => v i ≠ w i).card := rfl

/-- **Short words.** Exchanging the two least frequent letters changes at most two thirds of a word;
a word of one letter is changed to another. -/
theorem short_case {n : ℕ} (hn : 0 < n) (w : Fin n → Fin 3) (hw : SquareFree (List.ofFn w)) :
    ∃ v : Fin n → Fin 3, v ≠ w ∧ SquareFree (List.ofFn v) ∧ 3 * hammingDist v w ≤ 2 * n + 1 := by
  classical
  -- a letter `m` that occurs most often
  obtain ⟨m, hm⟩ := Finite.exists_max fun a : Fin 3 => (univ.filter fun i => w i = a).card
  have hsum : ∑ a : Fin 3, (univ.filter fun i => w i = a).card = n := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin 3)))
      (f := w) (fun _ _ => mem_coe.2 (mem_univ _))
    simpa using this.symm
  have hmax : n ≤ 3 * (univ.filter fun i => w i = m).card := by
    have := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 3))) => hm a
    rw [hsum] at this
    simpa using this
  -- a permutation `σ` that moves only letters other than `m`, or a letter in use
  have main : ∀ σ : Equiv.Perm (Fin 3), (∀ i, w i = m → σ (w i) = w i) → (∃ i, σ (w i) ≠ w i) →
      ∃ v : Fin n → Fin 3, v ≠ w ∧ SquareFree (List.ofFn v) ∧ 3 * hammingDist v w ≤ 2 * n + 1 := by
    intro σ h1 ⟨i, h2⟩
    refine ⟨fun i => σ (w i), fun h => h2 (congrFun h i), ?_, ?_⟩
    · have := hw.map σ
      rwa [List.map_ofFn] at this
    · rw [hammingDist_eq]
      have hd : (univ.filter fun i => σ (w i) ≠ w i).card + (univ.filter fun i => w i = m).card ≤
          n := by
        rw [← card_union_of_disjoint]
        · exact (card_le_univ _).trans (by simp)
        · rw [disjoint_left]
          intro i hi hi'
          exact (mem_filter.1 hi).2 (h1 i (mem_filter.1 hi').2)
      omega
  by_cases hall : ∀ i, w i = m
  · -- only one letter: the word has length one
    have hn1 : n = 1 := by
      by_contra hne
      refine hw [m] (by simp) ?_
      have : List.ofFn w = List.replicate n m := by
        rw [← List.ofFn_const]; congr 1; funext i; exact hall i
      rw [this, show n = 2 + (n - 2) by omega, List.replicate_add]
      exact ⟨[], List.replicate (n - 2) m, by simp [List.replicate]⟩
    subst hn1
    obtain ⟨b, hb⟩ : ∃ b, b ≠ m :=
      (by decide : ∀ m : Fin 3, ∃ b, b ≠ m) m
    refine ⟨fun _ => b, fun h => hb ((congrFun h 0).trans (hall 0)), ?_, ?_⟩
    · intro u hu hs
      have h1 := hs.length_le
      have h2 := List.length_pos_iff.2 hu
      simp only [List.length_append, List.length_ofFn] at h1
      omega
    · have := hammingDist_le_card_fintype (x := fun _ : Fin 1 => b) (y := w)
      simp only [Fintype.card_fin] at this
      omega
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    -- the two other letters
    obtain ⟨b, hb1, hb2⟩ : ∃ b, b ≠ m ∧ b ≠ w i := by
      have : ∀ a c : Fin 3, ∃ b, b ≠ a ∧ b ≠ c := by decide
      exact this m (w i)
    refine main (Equiv.swap (w i) b) (fun j hj => ?_) ⟨i, ?_⟩
    · rw [hj]; exact Equiv.swap_apply_of_ne_of_ne hi.symm hb1.symm
    · rw [Equiv.swap_apply_left]; exact hb2

/-- Every nonempty square-free word over three letters has a different square-free word of the same
length at Hamming distance at most 1082. -/
theorem exists_hammingDist_le (E : Est) {n : ℕ} (hn : 0 < n) (w : Fin n → Fin 3)
    (hw : SquareFree (List.ofFn w)) :
    ∃ v : Fin n → Fin 3, v ≠ w ∧ SquareFree (List.ofFn v) ∧ hammingDist v w ≤ 1082 := by
  classical
  by_cases hs : n < 1600
  · obtain ⟨v, h1, h2, h3⟩ := short_case hn w hw
    exact ⟨v, h1, h2, by omega⟩
  · obtain ⟨y, h1, h2, h3, i, h4⟩ := exists_near E hw (by simpa using hs)
    rw [List.length_ofFn] at h2
    have hy : List.ofFn (fun k : Fin n => y[k.1]'(by omega)) = y :=
      List.ext_getElem (by simp [h2]) (by simp)
    refine ⟨fun k => y[k.1]'(by omega), ?_, by rwa [hy], ?_⟩
    · intro h
      rw [h] at hy
      exact h3 hy.symm
    · rw [hammingDist_eq]
      have hsub : (univ.filter fun k : Fin n => y[k.1]'(by omega) ≠ w k).image Fin.val ⊆
          Ico i (i + 1082) := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
        by_contra hcon
        rw [mem_Ico] at hcon
        have := h4 k.1 (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_ofFn] at this
        simp only [k.2, dite_true, Option.some.injEq] at this
        exact (mem_filter.1 hk).2 this
      have := card_le_card hsub
      rwa [card_image_of_injective _ Fin.val_injective, Nat.card_Ico, Nat.add_sub_cancel_left] at this

/-- `w` is `k`-delicate square-free: it is nonempty and square-free, and changing between 1 and `k`
of its letters always creates a square. -/
def IsDelicate (k : ℕ) {n : ℕ} (w : Fin n → Fin 3) : Prop :=
  0 < n ∧ SquareFree (List.ofFn w) ∧
    ∀ v : Fin n → Fin 3, 1 ≤ hammingDist w v → hammingDist w v ≤ k → ¬ SquareFree (List.ofFn v)

/-- No finite word is 1082-delicate square-free over three letters. -/
theorem not_isDelicate (E : Est) {n : ℕ} (w : Fin n → Fin 3) : ¬ IsDelicate 1082 w := by
  rintro ⟨hn, hw, h⟩
  obtain ⟨v, h1, h2, h3⟩ := exists_hammingDist_le E hn w hw
  rw [hammingDist_comm] at h3
  exact h v (hammingDist_pos.2 h1.symm) h3 h2

end Delicate.Ternary
