import LeanProofs.SortTime.Pairs
import LeanProofs.SortTime.Samples
import LeanProofs.SortTime.Gap

/-! Union bound over all row orders. Column relabellings cost no factor. -/
namespace SortTime
noncomputable section
open Real Finset
open scoped Classical
variable {m n q p : ℕ}

theorem relabel (A : Mat m n) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n))
    (hf : Few (A ∘ ρ) q) (hp : Pairs (A ∘ ρ) q p) :
    Few (slice A ρ σ) q ∧ Pairs (slice A ρ σ) q p := by
  constructor
  · have he : pop (tr (slice A ρ σ)) q = pop (tr (A ∘ ρ)) q := by
      unfold pop
      apply card_bij (fun j _ => σ j)
      · exact fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ h => σ.injective h
      · intro i hi
        obtain ⟨t, rfl⟩ := σ.surjective i
        exact ⟨t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
    exact he.le.trans hf
  · intro i y hq hi hy
    obtain ⟨a, b, h1, h2, h3, h4⟩ := hp i y hq hi hy
    obtain ⟨u, rfl⟩ := σ.surjective a
    obtain ⟨v, rfl⟩ := σ.surjective b
    exact ⟨u, v, h1, h2, h3, h4⟩

theorem few_risk (ρ : Equiv.Perm (Fin m)) (hq : q ≤ m) :
    prob (fun A : Mat m n => ¬ Few (A ∘ ρ) q) ≤
      exp ((n : ℝ) * (1 / 2) ^ q - log 2 * width n) := by
  let P := fun x : Fin m → Bool => x ∘ Fin.castLE hq = fun _ => false
  have hp : prob P = (1 / 2 : ℝ) ^ q := pattern_prob _ (Fin.castLE_injective hq) _
  let E := fun Y : Mat n m => (width n : ℝ) ≤ hits P Y
  have hu := upper_tail (ι := Fin n) P (width n)
  rw [hp, Fintype.card_fin] at hu
  have he : prob E ≤ _ := prob_change_instance (J := (inferInstance : Fintype (Mat n m))) hu
  rw [← full_sample ρ (id : Fin n → Fin n) ρ.injective Function.injective_id] at he
  apply le_trans _ he
  apply prob_mono
  intro M h
  have h1 : width n < pop (tr (M ∘ ρ)) q := lt_of_not_ge h
  rw [pop_hits _ hq] at h1
  exact Nat.cast_le.mpr h1.le

theorem pairs_risk (ρ : Equiv.Perm (Fin m)) (R : ℝ)
    (hr : ∀ i : ℕ, q ≤ i → i < p → R ≤ pairRate n i q) :
    prob (fun A : Mat m n => ¬ Pairs (A ∘ ρ) q p) ≤ (m : ℝ) ^ 2 * exp (-R) := by
  let bad := fun z : Fin m × Fin m => fun A : Mat m n =>
    q ≤ z.1.val ∧ z.1.val < p ∧ z.1 < z.2 ∧ ¬ Opposite (A ∘ ρ) q z.1 z.2
  have hb (z) : prob (bad z) ≤ exp (-R) := by
    by_cases h : q ≤ z.1.val ∧ z.1.val < p ∧ z.1 < z.2
    · have hh := pair_risk (n := n) ρ h.1 h.2.2
      refine le_trans (prob_mono (fun _ hz => hz.2.2.2)) (hh.trans ?_)
      exact exp_le_exp.mpr (neg_le_neg (hr _ h.1 h.2.1))
    · have hz : ∀ A, ¬ bad z A := fun _ ha => h ⟨ha.1, ha.2.1, ha.2.2.1⟩
      have e : prob (bad z) = 0 := by simp [prob, avg, hz]
      rw [e]; positivity
  apply le_trans (prob_mono (Q := fun A => ∃ z, bad z A) _)
  · exact (union_bound bad).trans ((sum_le_sum (fun i _ => hb i)).trans (by simp [sq]))
  · intro A h
    by_contra! hh
    apply h
    intro i j hi hj hij
    exact Classical.byContradiction fun he => hh (i, j) ⟨hi, hj, hij, he⟩

theorem uniform_failure [NeZero m] (hq : q ≤ m) (hw : width n ≤ n)
    (R : ℝ) (hr : ∀ i : ℕ, q ≤ i → i < p → R ≤ pairRate n i q)
    (h1 : log 2 * width n - n / 4 ≤ -R) (h2 : R ≤ log 2 * width n)
    (h3 : (n : ℝ) * (1 / 2) ^ q - log 2 * width n ≤ -R) :
    prob (fun A : Mat m n => ¬ Detect A q p) ≤
      (m : ℝ) * (exp (-R) + exp (-R)) + m.factorial * (exp (-R) + (m : ℝ) ^ 2 * exp (-R)) := by
  let bad := fun ρ : Equiv.Perm (Fin m) => fun A : Mat m n =>
    ¬ Few (A ∘ ρ) q ∨ ¬ Pairs (A ∘ ρ) q p
  have hb (ρ) : prob (bad ρ) ≤ exp (-R) + (m : ℝ) ^ 2 * exp (-R) :=
    (union_two _ _).trans (add_le_add ((few_risk ρ hq).trans (exp_le_exp.mpr h3))
      (pairs_risk ρ R hr))
  let P := fun A : Mat m n => Holds (tr (SortTime.R A 0)) (width n)
  refine le_trans (prob_mono (Q := fun A => P A ∨ ∃ ρ, bad ρ A) ?_) ((union_two _ _).trans
    (add_le_add ((first_failure m n hw).trans ?_) ((union_bound bad).trans ?_)))
  · intro A ha
    by_contra! he
    apply ha
    apply detect_of_pairs he.1
    intro ρ σ
    have hh := he.2 ρ
    unfold bad at hh
    push Not at hh
    exact relabel A ρ σ hh.1 hh.2
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add (exp_le_exp.mpr h1)
    rw [one_div, inv_pow,← congrArg Inv.inv (exp_log (by positivity : 0 < (2 : ℝ) ^ width n)),
      ← exp_neg, exp_le_exp, log_pow]
    linarith
  · exact (sum_le_sum (fun i _ => hb i)).trans (by simp [Fintype.card_perm, mul_add])

end
end SortTime
