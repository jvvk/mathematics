import Mathlib

/-!
# Bookkeeping in the proof of Theorem 1.4 (monotone spirals)

The integers satisfy `K > M + 2`, `G ≥ 2K`, `P = G + K + M`, `ℓ₁ = K + 2`, `ℓ₂ = K + M - 1`, and the corrections
`e₂, e₃, e₄ ∈ [0, 1]`.

* `faces_zero`: at `λ = 0` the times satisfy `[σ, σ+K] ⊆ [t₁, t₂]` and `[t₄, t₃] ⊆ [σ+G, σ+P+1]`;
* `faces_one`: at `λ = 1`, `t₃ = q`, `t₄ ≤ q - ℓ₂`, `t₁ ≥ q - P - 1`, `t₂ ≤ q - P + K + 1`;
* `order`: `t₁ < t₂ < t₄ < t₃`, with total span at most `P + 1`;
* `integration_end`: the second interval in the integration argument ends by `y`;
* `final_containment`: `[v-P-1, v-P+K+1] ⊆ [x, v-ℓ₂]` once `v ≥ x + P + 1`.
-/

namespace InscribedRect

variable {K M G P ℓ₁ ℓ₂ σ q e₂ e₃ e₄ : ℝ}

theorem faces_zero (he₂ : 0 ≤ e₂) (he₃ : e₃ ≤ 1) (he₄ : 0 ≤ e₄) :
    σ ≤ σ ∧ σ + K ≤ σ + K + e₂ ∧ σ + G ≤ σ + G + e₄ ∧ σ + P + e₃ ≤ σ + P + 1 := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> linarith

theorem faces_one (hP : P = G + K + M) (hℓ₂ : ℓ₂ = K + M - 1)
    (he₂ : e₂ ≤ 1) (he₃ : 0 ≤ e₃) (he₃1 : e₃ ≤ 1) (he₄ : e₄ ≤ 1) :
    let t₁ := q - P - e₃
    t₁ + P + e₃ = q ∧ t₁ + G + e₄ ≤ q - ℓ₂ ∧ q - P - 1 ≤ t₁ ∧ t₁ + K + e₂ ≤ q - P + K + 1 := by
  intro t₁
  refine ⟨by simp only [t₁]; ring, ?_, ?_, ?_⟩ <;> simp only [t₁] <;> linarith

theorem order (hP : P = G + K + M) (hG : 2 * K ≤ G) (hK : M + 2 < K) (hM : 0 ≤ M)
    (t₁ : ℝ) (he₂ : 0 ≤ e₂) (he₂1 : e₂ ≤ 1) (he₃ : 0 ≤ e₃) (he₃1 : e₃ ≤ 1) (he₄ : 0 ≤ e₄) (he₄1 : e₄ ≤ 1) :
    t₁ < t₁ + K + e₂ ∧ t₁ + K + e₂ < t₁ + G + e₄ ∧ t₁ + G + e₄ < t₁ + P + e₃ ∧ t₁ + P + e₃ ≤ t₁ + (P + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem integration_end (hP : P = G + K + M) (hℓ₁ : ℓ₁ = K + 2) (hℓ₂ : ℓ₂ = K + M - 1) (hG : 2 * K ≤ G)
    (hK : 0 ≤ K) (y : ℝ) : y + ℓ₂ - P - 1 + ℓ₁ ≤ y := by
  subst hP hℓ₁ hℓ₂; linarith

theorem final_containment (hP : P = G + K + M) (hℓ₂ : ℓ₂ = K + M - 1) (hG : K ≤ G) (x v : ℝ)
    (hv : x + P + 1 ≤ v) : x ≤ v - P - 1 ∧ v - P + K + 1 ≤ v - ℓ₂ := by
  subst hP hℓ₂; constructor <;> linarith

/-- The choice of `n` and `K`: `n' = ⌊(L-K)/(K+M+1)⌋ > (1-δ) n` is possible. For `L = nK`, `n' ≥ (n-1)K/(K+M+1) - 1`;
we record the inequality `(n-1)K/(K+M+1) - 1 > (1-δ)n` once `K/(K+M+1) > 1 - δ/2` and `n` is large. -/
theorem block_count (n K M δ : ℝ) (hK : 0 < K) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hfrac : 1 - δ / 2 < K / (K + M + 1)) (hn : (2 + 2 * (K / (K + M + 1))) / δ < n) :
    (1 - δ) * n < (n - 1) * K / (K + M + 1) - 1 := by
  set r := K / (K + M + 1) with hr
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  have hrpos : 0 < r := by positivity
  have e : (n - 1) * K / (K + M + 1) = (n - 1) * r := by rw [hr]; ring
  rw [e]
  have hn' : 2 + 2 * r < δ * n := by
    rw [div_lt_iff₀ hδ] at hn; linarith
  have hnpos : 0 < n := by nlinarith
  have hm : n * (1 - r) < n * (δ / 2) := mul_lt_mul_of_pos_left (by linarith) hnpos
  nlinarith

end InscribedRect
