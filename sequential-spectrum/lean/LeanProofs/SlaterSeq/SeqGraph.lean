/-
Sequential labellings of a graph given by a list of edges.
-/
import LeanProofs.SlaterSeq.Basic

namespace SlaterSeq

open Finset

variable {V E : Type}

/-- The graph with one edge `e₁ e, e₂ e` for each `e`. -/
def graph (e₁ e₂ : E → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range fun e ↦ s(e₁ e, e₂ e))

lemma graph_adj {e₁ e₂ : E → V} (e : E) (h : e₁ e ≠ e₂ e) : (graph e₁ e₂).Adj (e₁ e) (e₂ e) :=
  (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, rfl⟩, h⟩

/-- A bijection `σ` from the vertices and edges to the slots `1, …, m` gives a `k`-sequential
labelling if the edges carry the right differences. -/
theorem isSequential_of [Fintype V] [Fintype E] {e₁ e₂ : E → V} {k : ℕ} (hk : 0 < k) {m : ℤ}
    (hm : 0 ≤ m) (σ : V ⊕ E → ℤ) (hinj : Function.Injective σ) (hr : Set.range σ = Set.Icc 1 m)
    (hd : ∀ e, σ (.inr e) + k - 1 = |σ (.inl (e₁ e)) - σ (.inl (e₂ e))|) :
    IsSequential (graph e₁ e₂) k ∧ (size (graph e₁ e₂) : ℤ) = m := by
  classical
  have hσ : ∀ z, 1 ≤ σ z ∧ σ z ≤ m := fun z ↦ by
    have : σ z ∈ Set.range σ := ⟨z, rfl⟩
    rw [hr] at this; exact this
  have hne : ∀ e, e₁ e ≠ e₂ e := fun e h ↦ by
    have h1 := hd e
    rw [h, sub_self, abs_zero] at h1
    have := (hσ (.inr e)).1
    omega
  let φ : E → (graph e₁ e₂).edgeSet := fun e ↦ ⟨s(e₁ e, e₂ e), graph_adj e (hne e)⟩
  have hval : ∀ e e', s(e₁ e, e₂ e) = s(e₁ e', e₂ e') → e = e' := fun e e' h ↦ by
    have h1 : |σ (.inl (e₁ e)) - σ (.inl (e₂ e))| = |σ (.inl (e₁ e')) - σ (.inl (e₂ e'))| := by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, abs_sub_comm]
    rw [← hd, ← hd] at h1
    exact Sum.inr_injective (hinj (by linarith))
  have hφ : Function.Bijective φ := by
    refine ⟨fun e e' h ↦ hval e e' (Subtype.ext_iff.1 h), fun ⟨e, he⟩ ↦ ?_⟩
    have h1 := he
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at h1
    obtain ⟨⟨e', rfl⟩, -⟩ := h1
    exact ⟨e', rfl⟩
  let ψ : E ≃ (graph e₁ e₂).edgeSet := Equiv.ofBijective φ hφ
  have hsize : (size (graph e₁ e₂) : ℤ) = m := by
    have h1 : Nat.card (V ⊕ E) = Nat.card (Set.Icc 1 m) :=
      by
      rw [← hr]; exact Nat.card_congr (Equiv.ofInjective σ hinj)
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Set.Icc 1 m), Fintype.card_ofFinset, Int.card_Icc] at h1
    rw [size, ← Nat.card_congr ψ, h1]
    omega
  refine ⟨⟨fun z ↦ (σ ((Equiv.sumCongr (Equiv.refl V) ψ).symm z) + k - 1).toNat, ?_, ?_, ?_⟩, hsize⟩
  · intro z z' h
    have h1 := hσ ((Equiv.sumCongr (Equiv.refl V) ψ).symm z)
    have h2 := hσ ((Equiv.sumCongr (Equiv.refl V) ψ).symm z')
    exact (Equiv.sumCongr (Equiv.refl V) ψ).symm.injective (hinj (by dsimp only at h; omega))
  · ext a
    constructor
    · rintro ⟨z, rfl⟩
      have h1 := hσ ((Equiv.sumCongr (Equiv.refl V) ψ).symm z)
      simp only [Set.mem_Ico]
      omega
    · intro ha
      rw [Set.mem_Ico] at ha
      have h1 : (a : ℤ) - k + 1 ∈ Set.range σ := by rw [hr]; constructor <;> omega
      obtain ⟨z, hz⟩ := h1
      refine ⟨Equiv.sumCongr (Equiv.refl V) ψ z, ?_⟩
      simp only [Equiv.symm_apply_apply, hz]
      omega
  · intro u v h
    obtain ⟨e, he⟩ := ψ.surjective ⟨s(u, v), h⟩
    have h0 : (Equiv.sumCongr (Equiv.refl V) ψ).symm (.inr ⟨s(u, v), h⟩) = .inr e := by
      rw [Equiv.symm_apply_eq, ← he]; rfl
    have hu : (Equiv.sumCongr (Equiv.refl V) ψ).symm (.inl u) = .inl u := rfl
    have hv : (Equiv.sumCongr (Equiv.refl V) ψ).symm (.inl v) = .inl v := rfl
    have h1 : s(e₁ e, e₂ e) = s(u, v) := congrArg Subtype.val he
    have h2 := hσ (.inr e)
    have h3 := hσ (.inl u)
    have h4 := hσ (.inl v)
    simp only [h0, hu, hv]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega), hd]
    have h5 : σ (.inl u) + k - 1 - (σ (.inl v) + k - 1) = σ (.inl u) - σ (.inl v) := by ring
    rw [h5]
    rcases Sym2.eq_iff.1 h1 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h6, h7]
    · rw [h6, h7, abs_sub_comm]

/-- What a `k`-sequential labelling says about the numbers of the vertices. -/
theorem IsSequential.vertices {G : SimpleGraph V} {k : ℕ} (h : IsSequential G k) :
    ∃ l : V → ℤ, Function.Injective l ∧ (∀ v, (k : ℤ) ≤ l v ∧ l v ≤ k + size G - 1) ∧
      (∀ u v, G.Adj u v → (k : ℤ) ≤ |l u - l v| ∧ |l u - l v| ≤ k + size G - 1 ∧
        |l u - l v| < size G ∧ ∀ w, |l u - l v| ≠ l w) ∧
      ∀ u v u' v', G.Adj u v → G.Adj u' v' → |l u - l v| = |l u' - l v'| → s(u, v) = s(u', v') := by
  obtain ⟨f, hinj, hr, hf⟩ := h
  have hmem : ∀ z, k ≤ f z ∧ f z < k + size G := fun z ↦ by
    have : f z ∈ Set.range f := ⟨z, rfl⟩
    rw [hr] at this; exact this
  refine ⟨fun v ↦ f (.inl v), fun u v h ↦ Sum.inl_injective (hinj (by dsimp only at h; exact_mod_cast h)),
    fun v ↦ ?_, fun u v h ↦ ?_, fun u v u' v' h h' he ↦ ?_⟩
  · have := hmem (.inl v); dsimp only; omega
  · have h1 := hmem (.inr ⟨s(u, v), h⟩)
    have h2 := edge_lt hr hf ⟨s(u, v), h⟩
    dsimp only
    rw [← hf u v h]
    refine ⟨by omega, by omega, by omega, fun w hw ↦ ?_⟩
    have := hinj (by exact_mod_cast hw : f (.inr ⟨s(u, v), h⟩) = f (.inl w))
    exact absurd this (by simp)
  · dsimp only at he
    rw [← hf u v h, ← hf u' v' h'] at he
    have := hinj (by exact_mod_cast he : f (.inr ⟨s(u, v), h⟩) = f (.inr ⟨s(u', v'), h'⟩))
    exact Subtype.ext_iff.1 (Sum.inr_injective this)

end SlaterSeq
