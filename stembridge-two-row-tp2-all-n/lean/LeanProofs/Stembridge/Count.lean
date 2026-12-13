import LeanProofs.Stembridge.Balance

/-!
# The global count: total source weight is at most total target weight (end of Section 6)

The switch map `φ (σ, i, m) = (τ, u, v, m)` (swap the heads of `X m`, `Y m`, then rewind the marks
`m` steps) has the left inverse `ψ (τ, u, v, m) = (σ_m, mk, m)` of Section 5, so it is injective.
It sends the support of the portions into the marked targets, where each portion is the amount
`recv` received. With `balance_target` this gives `source_le_target`, which is (2.4) of the paper
in normalised form, before the bridge to cycle types.
-/

open Finset Function

namespace Stembridge2Row

variable {n a b : ℕ}

/-- The mark on the `a`-cycle of the target produced at time `m`. -/
def tu (b : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) : Fin n :=
  ((tgt b σ i m) ^ m)⁻¹ (X σ i m)

/-- The mark on the `b`-cycle of the target produced at time `m`. -/
def tv (b : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) : Fin n :=
  ((tgt b σ i m) ^ m)⁻¹ (Y b σ i m)

noncomputable instance (σ : Equiv.Perm (Fin n)) (i : Fin n) : Decidable (IsSource σ i) :=
  inferInstanceAs (Decidable (minimalPeriod σ i = n))

noncomputable instance (τ : Equiv.Perm (Fin n)) (u v : Fin n) : Decidable (IsTarget a b τ u v) :=
  decidable_of_iff (minimalPeriod τ u = a ∧ minimalPeriod τ v = b)
    ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {σ : Equiv.Perm (Fin n)} {i : Fin n} {m : ℕ}

lemma X_tu : X (tgt b σ i m) (tu b σ i m) m = X σ i m := by simp [X, tu]

lemma X_tv : X (tgt b σ i m) (tv b σ i m) m = Y b σ i m := by simp [X, tv]

lemma sig_tgt : sig (tgt b σ i m) (tu b σ i m) (tv b σ i m) m = σ := by
  rw [sig, X_tu, X_tv, tgt, mul_assoc, Equiv.swap_mul_self, mul_one]

lemma mk_tgt : mk (tgt b σ i m) (tu b σ i m) (tv b σ i m) m = i := by
  rw [mk, sig_tgt, X_tu, X]; simp

lemma tgt_isTarget (hs : Shape a b n) (hsrc : IsSource σ i) (m : ℕ) :
    IsTarget a b (tgt b σ i m) (tu b σ i m) (tv b σ i m) where
  hu := by
    rw [← minimalPeriod_pow_apply _ _ m]
    show minimalPeriod _ (X (tgt b σ i m) (tu b σ i m) m) = a
    rw [X_tu]; exact mp_target_X hs hsrc m
  hv := by
    rw [← minimalPeriod_pow_apply _ _ m]
    show minimalPeriod _ (X (tgt b σ i m) (tv b σ i m) m) = b
    rw [X_tv]; exact mp_target_Y hs hsrc m

/-- `n · Σ_{n-cycles} W ≤ ab · Σ_{type (a,b)} W`, as sums over marked objects. -/
theorem source_le_target {x : Cut n → ℝ} (hx : ∀ c, 1 ≤ x c) (hs : Shape a b n) :
    ∑ p : Equiv.Perm (Fin n) × Fin n, (if IsSource p.1 p.2 then W x p.1 else 0) ≤
      ∑ q : Equiv.Perm (Fin n) × Fin n × Fin n,
        (if IsTarget a b q.1 q.2.1 q.2.2 then W x q.1 else 0) := by
  classical
  -- the portions, indexed by `((σ, i), m)`
  set g : (Equiv.Perm (Fin n) × Fin n) × ℕ → ℝ := fun p ↦
    if IsSource p.1.1 p.1.2 ∧ p.2 ≤ fc b p.1.1 p.1.2 then L (b := b) x p.1.1 p.1.2 p.2 else 0
  have hstep1 : ∀ p : Equiv.Perm (Fin n) × Fin n,
      (if IsSource p.1 p.2 then W x p.1 else 0) = ∑ m ∈ range n, g (p, m) := by
    intro p
    by_cases hsrc : IsSource p.1 p.2
    · have hfc := fc_lt hs hsrc
      rw [if_pos hsrc, ← sum_L hx hs hsrc]
      simp only [g, hsrc, true_and]
      rw [← sum_filter]
      congr 1
      ext m; simp only [mem_filter, mem_range]; omega
    · simp [g, hsrc]
  -- the switch map and its left inverse
  set φ : (Equiv.Perm (Fin n) × Fin n) × ℕ → (Equiv.Perm (Fin n) × Fin n × Fin n) × ℕ :=
    fun p ↦ ((tgt b p.1.1 p.1.2 p.2, tu b p.1.1 p.1.2 p.2, tv b p.1.1 p.1.2 p.2), p.2)
  have hφ : Injective φ := by
    intro p p' h
    obtain ⟨⟨σ, i⟩, m⟩ := p
    obtain ⟨⟨σ', i'⟩, m'⟩ := p'
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨⟨hτ, hu, hv⟩, rfl⟩ := h
    have hs1 := (sig_tgt (b := b) (σ := σ) (i := i) (m := m))
    have hs2 := (sig_tgt (b := b) (σ := σ') (i := i') (m := m))
    have hm1 := (mk_tgt (b := b) (σ := σ) (i := i) (m := m))
    have hm2 := (mk_tgt (b := b) (σ := σ') (i := i') (m := m))
    rw [hτ, hu, hv] at hs1 hm1
    rw [hs1] at hs2
    rw [hm1] at hm2
    rw [hs2, hm2]
  set G : (Equiv.Perm (Fin n) × Fin n × Fin n) × ℕ → ℝ :=
    fun q ↦ recv b x q.1.1 q.1.2.1 q.1.2.2 q.2
  have hG : ∀ p, G (φ p) = g p := by
    rintro ⟨⟨σ, i⟩, m⟩
    simp only [G, φ, g, recv, Elig, sig_tgt, mk_tgt]
  set D := (univ : Finset (Equiv.Perm (Fin n) × Fin n)) ×ˢ range n
  set T := (univ.filter fun q : Equiv.Perm (Fin n) × Fin n × Fin n ↦
    IsTarget a b q.1 q.2.1 q.2.2) ×ˢ range n
  have hGnn : ∀ q, 0 ≤ G q := fun q ↦ recv_nonneg hx _ _ _ _
  calc ∑ p : Equiv.Perm (Fin n) × Fin n, (if IsSource p.1 p.2 then W x p.1 else 0)
      = ∑ p ∈ D, g p := by
        rw [sum_product]; exact sum_congr rfl fun p _ ↦ hstep1 p
    _ = ∑ p ∈ D.filter (fun p ↦ g p ≠ 0), g p := (sum_filter_ne_zero _).symm
    _ = ∑ p ∈ D.filter (fun p ↦ g p ≠ 0), G (φ p) := sum_congr rfl fun p _ ↦ (hG p).symm
    _ = ∑ q ∈ (D.filter (fun p ↦ g p ≠ 0)).image φ, G q :=
        (sum_image fun p _ p' _ h ↦ hφ h).symm
    _ ≤ ∑ q ∈ T, G q := by
        refine sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun q _ _ ↦ hGnn q
        obtain ⟨⟨⟨σ, i⟩, m⟩, hp, rfl⟩ := mem_image.1 hq
        simp only [mem_filter, D, mem_product, mem_univ, true_and, mem_range, g, ne_eq,
          ite_eq_right_iff, not_forall] at hp
        obtain ⟨hm, ⟨hsrc, -⟩, -⟩ := hp
        simp only [T, φ, mem_product, mem_filter, mem_univ, true_and, mem_range]
        exact ⟨tgt_isTarget hs hsrc m, hm⟩
    _ = ∑ q ∈ univ.filter (fun q : Equiv.Perm (Fin n) × Fin n × Fin n ↦
          IsTarget a b q.1 q.2.1 q.2.2), ∑ m ∈ range n, recv b x q.1 q.2.1 q.2.2 m := by
        rw [sum_product]
    _ ≤ ∑ q ∈ univ.filter (fun q : Equiv.Perm (Fin n) × Fin n × Fin n ↦
          IsTarget a b q.1 q.2.1 q.2.2), W x q.1 := by
        refine sum_le_sum fun q hq ↦ ?_
        exact balance_target hx hs (mem_filter.1 hq).2
    _ = _ := by rw [sum_filter]

end Stembridge2Row
