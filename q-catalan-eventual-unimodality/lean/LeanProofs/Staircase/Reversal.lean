/-
Staircase unimodality, the reversal lemma and the Dyck split (paper: Lemma `lem:reversal` and
equation `eq:dyck-split`, Section 8).

A word `U : Fin (2n) → Bool` is 0-indexed (`U k` is the paper's `U_{k+1}`); `S U i = X_0 + ⋯ + X_{i-1}` is the walk
after `i` steps (`S U 0 = 0`). The reversal is `ρ U = !U ∘ rev`, the paper's `u'_i = 1 - u_{2n+1-i}`.

* `rho_rho`: `ρ` is an involution; `weight_rho`: it preserves the product law `ProductLaw.weight`;
* `ups_rho`, `W_rho`: on `{C = n}` it preserves `C` and `W`;
* `S_rho`: on `{C = n}`, `S'_i = S_{2n-i}` for `i ≤ 2n`;
* the events `E'_K`, `E''_K := E'_K ∘ ρ`, `V_L`, `V_R := V_L ∘ ρ`, so `ρ` exchanges each pair (`E''_rho`, `V_R_rho`);
* `dyck_split`: for `K ≤ n`, on `{C = n}`: `𝒟 ⟺ E'_K ∧ E''_K ∧ ¬V_L ∧ ¬V_R`.
-/
import Mathlib
import LeanProofs.Staircase.ProductLaw
import LeanProofs.Staircase.Saddle

namespace Staircase.Reversal

open Finset

variable {n : ℕ}

/-- The walk after `i` steps. -/
def S (U : Fin (2 * n) → Bool) (i : ℕ) : ℤ :=
  ∑ k ∈ univ.filter (fun k : Fin (2 * n) => (k : ℕ) < i), ProductLaw.X U k

/-- The reversed word `u'_i = 1 - u_{2n+1-i}`. -/
def rho (U : Fin (2 * n) → Bool) : Fin (2 * n) → Bool := fun i => !U (Fin.rev i)

theorem rho_rho (U : Fin (2 * n) → Bool) : rho (rho U) = U := by
  funext i; simp [rho]

/-- `ρ` preserves the product law, by `p_k + p_{2n+1-k} = 1`. -/
theorem weight_rho (s : ℝ) (U : Fin (2 * n) → Bool) :
    ProductLaw.weight n s (rho U) = ProductLaw.weight n s U := by
  unfold ProductLaw.weight rho
  have hrev : ∀ k : Fin (2 * n), ProductLaw.p n s (Fin.rev k) = 1 - ProductLaw.p n s k := by
    intro k
    rw [Saddle.q_fin, Saddle.q_fin, Fin.val_rev,
      show 2 * n - (k + 1) = 2 * n - 1 - k by omega]
    exact Saddle.q_rev n s k k.isLt
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun k => ?_)
  simp only [Fin.revPerm_apply]
  have h := hrev (Fin.rev k)
  rw [Fin.rev_rev] at h
  cases U (Fin.rev k) <;> simp [h]

lemma ups_add (U : Fin (2 * n) → Bool) :
    ProductLaw.ups U + (univ.filter (fun k => U k = false)).card = 2 * n := by
  unfold ProductLaw.ups
  rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h => by simp [h])]
  rw [show univ.filter (fun k => U k = true) ∪ univ.filter (fun k => U k = false) = univ by
    ext k; cases U k <;> simp]
  simp

theorem ups_rho (U : Fin (2 * n) → Bool) : ProductLaw.ups (rho U) + ProductLaw.ups U = 2 * n := by
  have h : ProductLaw.ups (rho U) = (univ.filter (fun k => U k = false)).card := by
    unfold ProductLaw.ups rho
    rw [← card_map Fin.revPerm.toEmbedding]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv]
    simp [Fin.revPerm_apply, Fin.rev_rev]
  rw [h, add_comm, ups_add]

lemma ups_rho_eq (U : Fin (2 * n) → Bool) (hU : ProductLaw.ups U = n) : ProductLaw.ups (rho U) = n := by
  have := ups_rho U; omega

lemma sum_ind (U : Fin (2 * n) → Bool) :
    ∑ k : Fin (2 * n), (if U k then (1 : ℤ) else 0) = ProductLaw.ups U := by
  rw [ProductLaw.ups, Finset.card_filter]; push_cast; rfl

/-- `ρ` preserves `W` on `{C = n}`. -/
theorem W_rho (U : Fin (2 * n) → Bool) (hU : ProductLaw.ups U = n) : ProductLaw.W (rho U) = ProductLaw.W U := by
  unfold ProductLaw.W rho
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (2 * n)))]
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  -- ∑ (2n - k) [¬U_k] = ∑ (2n - k) - ∑ (2n - k) [U_k]
  have e : ∀ k : Fin (2 * n), (if (!U k) = true then (((2 * n - (k + 1) : ℕ) : ℤ) + 1) else 0) =
      ((2 * n : ℤ) - k) - ((2 * n + 1 : ℤ) * (if U k then 1 else 0) - (if U k then ((k : ℤ) + 1) else 0)) := by
    intro k
    have hk := k.isLt
    rw [Nat.cast_sub (by omega)]
    cases U k <;> simp <;> ring
  have e' : ∀ k : Fin (2 * n), (if (!U k) = true then (((2 * n - (k + 1) : ℕ) : ℤ) + 1) else 0) +
      (2 * n + 1 : ℤ) * (if U k then 1 else 0) = ((2 * n : ℤ) - k) + (if U k then ((k : ℤ) + 1) else 0) := by
    intro k; rw [e k]; ring
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun k _ => e' k)
  simp only [sum_add_distrib] at hs
  rw [← mul_sum, sum_ind, hU] at hs
  have g : ∑ k : Fin (2 * n), ((2 * n : ℤ) - k) = n * (2 * n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (2 * n : ℤ) - k) (2 * n), sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    have := ProductLaw.gauss (2 * n)
    push_cast at this ⊢
    linarith
  rw [g] at hs; linarith

/-- The full walk ends at `S_{2n} = 2C - 2n`. -/
lemma S_end (U : Fin (2 * n) → Bool) : S U (2 * n) = 2 * (ProductLaw.ups U : ℤ) - 2 * n := by
  unfold S
  rw [filter_true_of_mem fun k _ => k.isLt]
  have : ∀ k : Fin (2 * n), ProductLaw.X U k = 2 * (if U k then 1 else 0) - 1 := ProductLaw.X_eq U
  rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, sum_ind]
  simp

/-- The reversed walk: `S'_i = S_{2n-i} - S_{2n}` for `i ≤ 2n`. -/
theorem S_rho_general (U : Fin (2 * n) → Bool) (i : ℕ) (hi : i ≤ 2 * n) :
    S (rho U) i = S U (2 * n - i) - S U (2 * n) := by
  unfold S rho
  have hX : ∀ k : Fin (2 * n), ProductLaw.X (fun j => !U (Fin.rev j)) k = -ProductLaw.X U (Fin.rev k) := by
    intro k; simp only [ProductLaw.X]; by_cases h : U (Fin.rev k) <;> simp [h]
  simp_rw [hX, sum_neg_distrib]
  -- reindex k ↦ rev k: {k < i} ↦ {2n - i ≤ k'}
  have hre : ∑ k ∈ univ.filter (fun k : Fin (2 * n) => (k : ℕ) < i), ProductLaw.X U (Fin.rev k) =
      ∑ k ∈ univ.filter (fun k : Fin (2 * n) => ¬ (k : ℕ) < 2 * n - i), ProductLaw.X U k := by
    refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hk ⊢; omega
    · intro k hk; simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hk ⊢; omega
    · intro k _; simp
    · intro k _; simp
    · intro k _; rfl
  rw [hre]
  rw [filter_true_of_mem (s := univ) (p := fun k : Fin (2 * n) => (k : ℕ) < 2 * n) fun k _ => k.isLt]
  rw [← sum_filter_add_sum_filter_not univ (fun k : Fin (2 * n) => (k : ℕ) < 2 * n - i)]
  ring

/-- **`S'_i = S_{2n-i}` on `{C = n}`.** -/
theorem S_rho (U : Fin (2 * n) → Bool) (hU : ProductLaw.ups U = n) (i : ℕ) (hi : i ≤ 2 * n) :
    S (rho U) i = S U (2 * n - i) := by
  rw [S_rho_general U i hi, S_end, hU]; ring

/-- `E'_K`: the walk stays nonnegative up to time `K`. -/
def E1 (K : ℕ) (U : Fin (2 * n) → Bool) : Prop := ∀ k ≤ K, 0 ≤ S U k

/-- `E''_K`: the reversed walk stays nonnegative up to time `K`. -/
def E2 (K : ℕ) (U : Fin (2 * n) → Bool) : Prop := E1 K (rho U)

/-- `V_L`: the walk is negative at some time in `(K, n]`. -/
def VL (K : ℕ) (U : Fin (2 * n) → Bool) : Prop := ∃ k, K < k ∧ k ≤ n ∧ S U k < 0

/-- `V_R`: the reversed walk is negative at some time in `(K, n]`. -/
def VR (K : ℕ) (U : Fin (2 * n) → Bool) : Prop := VL K (rho U)

/-- `𝒟`: the Dyck event. -/
def Dyck (U : Fin (2 * n) → Bool) : Prop := ∀ k ≤ 2 * n, 0 ≤ S U k

/-- `ρ` exchanges `E'_K` with `E''_K` and `V_L` with `V_R`. -/
theorem E_exchange (K : ℕ) (U : Fin (2 * n) → Bool) : E2 K (rho U) ↔ E1 K U := by
  simp [E2, rho_rho]

theorem V_exchange (K : ℕ) (U : Fin (2 * n) → Bool) : VR K (rho U) ↔ VL K U := by
  simp [VR, rho_rho]

/-- **Dyck split** (`eq:dyck-split`): for `K ≤ n`, on `{C = n}`, `𝒟 = E'_K ∩ E''_K ∩ V_L^c ∩ V_R^c`. -/
theorem dyck_split (K : ℕ) (hK : K ≤ n) (U : Fin (2 * n) → Bool) (hU : ProductLaw.ups U = n) :
    Dyck U ↔ E1 K U ∧ E2 K U ∧ ¬ VL K U ∧ ¬ VR K U := by
  have hrev : ∀ i ≤ 2 * n, S (rho U) i = S U (2 * n - i) := fun i hi => S_rho U hU i hi
  simp only [Dyck, E1, E2, VL, VR, not_exists, not_and, not_lt]
  constructor
  · intro hD
    refine ⟨fun k hk => hD k (by omega), fun k hk => ?_, fun k _ hk => hD k (by omega), fun k _ hk => ?_⟩
    · rw [hrev k (by omega)]; exact hD _ (by omega)
    · rw [hrev k (by omega)]; exact hD _ (by omega)
  · rintro ⟨h1, h2, h3, h4⟩ k hk
    by_cases a : k ≤ K
    · exact h1 k a
    by_cases b : k ≤ n
    · exact h3 k (by omega) b
    -- k > n: write k = 2n - i with i < n
    have e : k = 2 * n - (2 * n - k) := by omega
    rw [e, ← hrev (2 * n - k) (by omega)]
    by_cases c : 2 * n - k ≤ K
    · exact h2 _ c
    · exact h4 _ (by omega) (by omega)

end Staircase.Reversal
