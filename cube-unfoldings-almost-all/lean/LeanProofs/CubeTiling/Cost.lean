import LeanProofs.CubeTiling.Run
import LeanProofs.CubeTiling.Batch4

/-!
# The cost of a partial assignment of a batch
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {N : ℕ} [NeZero N] {ι W Δ : Type} [Fintype ι] [Fintype W] [Fintype Δ]

/-- `δ` is not decided by `A`, it is decided by the values in `M`, and it takes the value zero. -/
def Hit (d : Δ → ι → ℤ) (A : Finset ι) (t : ι → ZMod N) {p : ι → Prop} (M : Finset ({i // p i} × ZMod N))
    (δ : Δ) : Prop :=
  ¬ In A (d δ) ∧ ∃ τ : ι → ZMod N, (∀ i ∈ A, τ i = t i) ∧
    (∀ i, i ∉ A → d δ i ≠ 0 → ∃ h : p i, (⟨i, h⟩, τ i) ∈ M) ∧ val τ (d δ) = 0

def cost (d : Δ → ι → ℤ) (A : Finset ι) (t : ι → ZMod N) {p : ι → Prop}
    (M : Finset ({i // p i} × ZMod N)) : ℝ := #(univ.filter (Hit d A t M))

variable {d : Δ → ι → ℤ} {A : Finset ι} {t : ι → ZMod N} {p : ι → Prop}

theorem Hit.mono {M M' : Finset ({i // p i} × ZMod N)} (h : M ⊆ M') {δ : Δ} (hδ : Hit d A t M δ) :
    Hit d A t M' δ := by
  obtain ⟨h1, τ, h2, h3, h4⟩ := hδ
  exact ⟨h1, τ, h2, fun i hi hd => (h3 i hi hd).imp fun _ h' => h h', h4⟩

theorem cost_empty : cost d A t (∅ : Finset ({i // p i} × ZMod N)) = 0 := by
  unfold cost
  rw [Finset.filter_eq_empty_iff.2]
  · simp
  · rintro δ - ⟨h1, τ, _, h3, _⟩
    apply h1
    intro i hi
    by_contra hd
    obtain ⟨_, h⟩ := h3 i hi hd
    simp at h

theorem cost_nonneg (M : Finset ({i // p i} × ZMod N)) : 0 ≤ cost d A t M := by
  unfold cost; positivity

theorem cost_mono (M : Finset ({i // p i} × ZMod N)) (q : {i // p i} × ZMod N) :
    cost d A t M ≤ cost d A t (insert q M) := by
  have h : univ.filter (Hit d A t M) ⊆ univ.filter (Hit d A t (insert q M)) := fun δ hδ =>
    mem_filter.2 ⟨mem_univ _, Hit.mono (subset_insert _ _) (mem_filter.1 hδ).2⟩
  unfold cost
  exact_mod_cast Finset.card_le_card h

theorem cost_rate (hd : ∀ δ i, |d δ i| ≤ 24) (hp : ∀ i, p i → i ∉ A)
    (M : Finset ({i // p i} × ZMod N)) (hM : Functional M) :
    ∑ q : {i // p i} × ZMod N,
      (if ∃ z, (q.1, z) ∈ M then 0 else cost d A t (insert q M) - cost d A t M) ≤
        24 * Fintype.card Δ := by
  let nw : {i // p i} × ZMod N → Δ → Prop := fun q δ =>
    (¬ ∃ z, (q.1, z) ∈ M) ∧ Hit d A t (insert q M) δ ∧ ¬ Hit d A t M δ
  have h1 : ∀ q : {i // p i} × ZMod N,
      (if ∃ z, (q.1, z) ∈ M then 0 else cost d A t (insert q M) - cost d A t M) ≤
        #(univ.filter (nw q)) := by
    intro q
    split_ifs with h
    · positivity
    · have : univ.filter (Hit d A t (insert q M)) ⊆ univ.filter (Hit d A t M) ∪ univ.filter (nw q) := by
        intro δ hδ
        by_cases h' : Hit d A t M δ
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h'⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hδ).2, h'⟩)
      have h2 : (#(univ.filter (Hit d A t (insert q M))) : ℝ) ≤
          #(univ.filter (Hit d A t M)) + #(univ.filter (nw q)) := by
        exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      unfold cost; linarith
  have h2 : ∀ δ : Δ, #(univ.filter fun q => nw q δ) ≤ 24 := by
    intro δ
    rcases (univ.filter fun q => nw q δ).eq_empty_or_nonempty with h | ⟨q0, hq0⟩
    · rw [h]; simp
    obtain ⟨h01, ⟨h02, τ0, h03, h04, h05⟩, h06⟩ := (mem_filter.1 hq0).2
    -- the new variable occurs in the form
    have hne : ∀ q, nw q δ → d δ q.1 ≠ 0 := by
      rintro q ⟨h1, ⟨h2, τ, h3, h4, h5⟩, h6⟩ h0
      refine h6 ⟨h2, τ, h3, fun i hi hdi => ?_, h5⟩
      obtain ⟨h, h'⟩ := h4 i hi hdi
      refine ⟨h, (mem_insert.1 h').resolve_left fun h7 => hdi ?_⟩
      rw [← h7] at h0; exact h0
    have hq0d := hne q0 (mem_filter.1 hq0).2
    have hz : ∀ q, nw q δ → q.1 = q0.1 ∧ ((d δ q0.1 : ℤ) : ZMod N) * q.2 = (d δ q0.1 : ZMod N) * q0.2 := by
      intro q hq
      have hqd := hne q hq
      obtain ⟨h1, ⟨h2, τ, h3, h4, h5⟩, h6⟩ := hq
      have e1 : q.1 = q0.1 := by
        obtain ⟨h, h'⟩ := h4 q0.1 (hp _ q0.1.2) hq0d
        rcases mem_insert.1 h' with h7 | h7
        · exact (congrArg Prod.fst h7).symm
        · exact absurd ⟨_, h7⟩ h01
      refine ⟨e1, ?_⟩
      have v1 : ∀ (r : {i // p i} × ZMod N) (σ : ι → ZMod N),
          (∀ i, i ∉ A → d δ i ≠ 0 → ∃ h : p i, (⟨i, h⟩, σ i) ∈ insert r M) → (¬ ∃ z, (r.1, z) ∈ M) →
          d δ r.1 ≠ 0 → σ r.1 = r.2 := by
        intro r σ h h8 h9
        obtain ⟨_, h'⟩ := h r.1 (hp _ r.1.2) h9
        rcases mem_insert.1 h' with h7 | h7
        · exact congrArg Prod.snd h7
        · exact absurd ⟨_, h7⟩ h8
      have t1 := v1 q τ h4 h1 hqd
      have t0 := v1 q0 τ0 h04 h01 hq0d
      have others : ∀ i : ι, i ≠ q0.1.1 → d δ i ≠ 0 → τ i = τ0 i := by
        intro i hi hdi
        by_cases hA : i ∈ A
        · rw [h3 i hA, h03 i hA]
        · obtain ⟨g1, g2⟩ := h4 i hA hdi
          obtain ⟨g3, g4⟩ := h04 i hA hdi
          have g5 := (mem_insert.1 g2).resolve_left fun h7 =>
            hi (by rw [← e1, ← congrArg Prod.fst h7])
          have g6 := (mem_insert.1 g4).resolve_left fun h7 => hi (by rw [← congrArg Prod.fst h7])
          exact congrArg Prod.snd (hM _ g5 _ g6 rfl)
      have v2 : val τ (d δ) - val τ0 (d δ) = (d δ q0.1 : ZMod N) * (τ q0.1 - τ0 q0.1) := by
        unfold val
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q0.1.1]
        · ring
        · intro i _ hi
          by_cases hdi : d δ i = 0
          · simp [hdi]
          · rw [others i hi hdi, sub_self]
        · simp
      rw [h5, h05, sub_self] at v2
      rw [e1] at t1
      rw [t1, t0] at v2
      linear_combination -v2
    have : univ.filter (fun q => nw q δ) ⊆ (univ.filter fun z : ZMod N =>
        ((d δ q0.1 : ℤ) : ZMod N) * z = (d δ q0.1 : ZMod N) * q0.2).image fun z => (q0.1, z) := by
      intro q hq
      obtain ⟨e1, e2⟩ := hz q (mem_filter.1 hq).2
      exact mem_image.2 ⟨q.2, mem_filter.2 ⟨mem_univ _, e2⟩, by rw [← e1]⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans
      ((card_int_mul_eq hq0d _).trans ?_))
    have := abs_le.1 (hd δ q0.1); omega
  calc _ ≤ ∑ q, (#(univ.filter (nw q)) : ℝ) := Finset.sum_le_sum fun q _ => h1 q
    _ = ∑ δ, (#(univ.filter fun q => nw q δ) : ℝ) := by
        simp only [Finset.card_filter]; push_cast; exact Finset.sum_comm
    _ ≤ ∑ _δ : Δ, (24 : ℝ) := Finset.sum_le_sum fun δ _ => by exact_mod_cast h2 δ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end CubeTiling
