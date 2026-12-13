import LeanProofs.Stembridge.Target

/-!
# The balance at a target (Section 6)

For a target `(τ, u, v)` and an eligible time `m`, `Rs m` is the list of rectangles of the source
rebuilt at time `m`, `H m = B_W(Rs m, first m)` with `W = W_τ`, and `recv m` is the portion the
target receives at time `m` (zero if `m` is not eligible).

* `elig_step` : the two cases of Section 6 (Case 1: step `m` of `τ` uncrossed; Case 2: crossing).
* `balance_from` : the inductive claim "before time `m_j` the balance is at least `H_{m_j}`".
* `balance_target` : the total received by a target is at most `W_τ`.
-/

open Finset Function

namespace Stembridge2Row

variable {n a b : ℕ}

/-- Rectangles of the source rebuilt at time `m`. -/
def Rs (b : ℕ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) : ℕ → Finset (Cut n) :=
  Rsrc b (sig τ u v m) (mk τ u v m)

/-- `H_m = B_{W_τ}(R^{(m)}_0, …, R^{(m)}_{m-1})`. -/
noncomputable def H (b : ℕ) (x : Cut n → ℝ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) : ℝ :=
  B x (expo τ) (Rs b τ u v m) m

open Classical in
/-- The portion received by the target at time `m`. -/
noncomputable def recv (b : ℕ) (x : Cut n → ℝ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) :
    ℝ :=
  if Elig b τ u v m then L (b := b) x (sig τ u v m) (mk τ u v m) m else 0

lemma recv_nonneg {x : Cut n → ℝ} (hx : ∀ c, 1 ≤ x c) (τ : Equiv.Perm (Fin n)) (u v : Fin n)
    (m : ℕ) : 0 ≤ recv b x τ u v m := by
  unfold recv
  split_ifs
  · exact L_nonneg hx _ _ _
  · exact le_rfl

lemma sig_mul_swap (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) :
    sig τ u v m * Equiv.swap (X τ u m) (X τ v m) = τ := by
  simp [sig, mul_assoc]

lemma fc_le_of_not_uncr {σ : Equiv.Perm (Fin n)} {i : Fin n} {m : ℕ} (h : ¬ Uncr b σ i m) :
    fc b σ i ≤ m := by
  by_contra h'
  exact h (uncr_of_lt_fc (by omega))

section Step

variable {x : Cut n → ℝ} (hx : ∀ c, 1 ≤ x c) {τ : Equiv.Perm (Fin n)} {u v : Fin n}
  (hs : Shape a b n) (ht : IsTarget a b τ u v)
include hx hs ht

/-- The two cases of Section 6 at an eligible time `m`. -/
lemma elig_step {m : ℕ} (hm : m < n) (he : Elig b τ u v m) :
    Feasible (expo τ) (Rs b τ u v m) m ∧
    L (b := b) x (sig τ u v m) (mk τ u v m) m ≤ H b x τ u v m ∧
    (((X τ u m).val < (X τ v m).val ↔ (X τ u (m + 1)).val < (X τ v (m + 1)).val) →
      Feasible (expo τ) (Rs b τ u v m) (m + 1) ∧
      L (b := b) x (sig τ u v m) (mk τ u v m) m =
        H b x τ u v m - B x (expo τ) (Rs b τ u v m) (m + 1)) := by
  have hUV : X τ u m ≠ X τ v m := U_ne_V hs ht m m
  have hUV1 : (X τ u (m + 1)).val ≠ (X τ v (m + 1)).val :=
    fun h ↦ U_ne_V hs ht (m + 1) (m + 1) (Fin.ext h)
  have hRm : Rs b τ u v m m = rect (X τ u m) (X τ v m) (X τ u (m + 1)) (X τ v (m + 1)) :=
    Rs_m hs ht m
  have hOrd : (Ord b (sig τ u v m) (mk τ u v m) m ↔ (X τ u m).val < (X τ v m).val) := by
    simp [Ord, X_mk_m, Y_mk_m hs ht]
  have hOrd1 : (Ord b (sig τ u v m) (mk τ u v m) (m + 1) ↔
      (X τ v (m + 1)).val < (X τ u (m + 1)).val) := by
    simp [Ord, X_mk_succ, Y_mk_succ hs ht]
  by_cases hT : ((X τ u m).val < (X τ v m).val ↔ (X τ u (m + 1)).val < (X τ v (m + 1)).val)
  · -- Case 1: step `m` of `τ` is uncrossed, so step `m` of `σ_m` is the first crossing.
    have hunc : (X τ u m).val < (X τ v m).val ↔
        (sig τ u v m (X τ v m)).val < (sig τ u v m (X τ u m)).val := by
      rw [sig_U, sig_V]; exact hT
    have hexp : expo τ = fun c ↦ expo (sig τ u v m) c + ind (Rs b τ u v m m) c := by
      funext c
      have := expo_swap (sig τ u v m) hUV hunc c
      rw [sig_mul_swap, sig_U, sig_V, ← rect_swap_heads] at this
      rw [this, hRm]
    have hcross : ¬ Uncr b (sig τ u v m) (mk τ u v m) m := by
      unfold Uncr; rw [hOrd, hOrd1]; omega
    have hfc : fc b (sig τ u v m) (mk τ u v m) = m :=
      le_antisymm (fc_le_of_not_uncr hcross) he.2
    have hL : L (b := b) x (sig τ u v m) (mk τ u v m) m =
        B x (expo (sig τ u v m)) (Rs b τ u v m) m := by
      simp [L, hfc, Rs]
    have feas : Feasible (expo (sig τ u v m)) (Rs b τ u v m) m :=
      feasible_src hs he.1 he.2
    have hH : H b x τ u v m = B x (fun c ↦ expo (sig τ u v m) c + ind (Rs b τ u v m m) c)
        (Rs b τ u v m) m := by
      rw [H, hexp]
    have hdiv := B_add_ind_div hx feas
    have feas1 : Feasible (expo τ) (Rs b τ u v m) (m + 1) := by rw [hexp]; exact feas.add_ind
    have hsplit := B_split hx feas1
    have hB1 := B_nonneg hx (expo τ) (Rs b τ u v m) (m + 1)
    have hLH : L (b := b) x (sig τ u v m) (mk τ u v m) m =
        H b x τ u v m - B x (expo τ) (Rs b τ u v m) (m + 1) := by
      rw [hL, ← hdiv, ← hH, H]
      rw [H] at hH
      linarith
    exact ⟨feas1.mono (Nat.le_succ m), by rw [hLH]; linarith, fun _ ↦ ⟨feas1, hLH⟩⟩
  · -- Case 2: step `m` of `τ` is crossing; `m` is before the first crossing of `σ_m`.
    have hunc : (X τ u m).val < (X τ v m).val ↔ (τ (X τ v m)).val < (τ (X τ u m)).val := by
      rw [← X_succ, ← X_succ]; omega
    have hexp : expo (sig τ u v m) = fun c ↦ expo τ c + ind (Rs b τ u v m m) c := by
      funext c
      have := expo_swap τ hUV hunc c
      rw [← X_succ, ← X_succ, ← hRm] at this
      exact this
    have hun : Uncr b (sig τ u v m) (mk τ u v m) m := by
      unfold Uncr; rw [hOrd, hOrd1]; omega
    have hlt : m < fc b (sig τ u v m) (mk τ u v m) := by
      rcases lt_or_eq_of_le he.2 with h | h
      · exact h
      · exfalso
        have hfc : fc b (sig τ u v m) (mk τ u v m) < n := by rw [← h]; exact hm
        have h2 := not_uncr_fc hfc
        rw [← h] at h2
        exact h2 hun
    have hL : L (b := b) x (sig τ u v m) (mk τ u v m) m =
        B x (expo (sig τ u v m)) (Rs b τ u v m) m / P x (Rs b τ u v m m) := by
      simp [L, hlt, Rs]
    have feas1 : Feasible (expo (sig τ u v m)) (Rs b τ u v m) (m + 1) :=
      feasible_src hs he.1 hlt
    rw [hexp] at feas1
    have feas : Feasible (expo τ) (Rs b τ u v m) m := feas1.of_add_ind
    have hLH : L (b := b) x (sig τ u v m) (mk τ u v m) m = H b x τ u v m := by
      rw [hL, hexp, B_add_ind_div hx feas, H]
    exact ⟨feas, hLH.le, fun h ↦ absurd h hT⟩

end Step

section Balance

variable {x : Cut n → ℝ} (hx : ∀ c, 1 ≤ x c) {τ : Equiv.Perm (Fin n)} {u v : Fin n}
  (hs : Shape a b n) (ht : IsTarget a b τ u v)
include hx hs ht

/-- Section 6: from an eligible time `m` on, the target receives at most `H_m`. -/
lemma balance_from : ∀ m < n, Elig b τ u v m →
    ∑ k ∈ Ico m n, recv b x τ u v k ≤ H b x τ u v m := by
  classical
  suffices H' : ∀ d m, n - m = d → m < n → Elig b τ u v m →
      ∑ k ∈ Ico m n, recv b x τ u v k ≤ H b x τ u v m from fun m hm he ↦ H' _ m rfl hm he
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hd hm he
    obtain ⟨feas, hLH, hcase⟩ := elig_step hx hs ht hm he
    have hrecv : recv b x τ u v m = L (b := b) x (sig τ u v m) (mk τ u v m) m := by
      simp [recv, he]
    rw [sum_eq_sum_Ico_succ_bot hm, hrecv]
    by_cases hex : ∃ k, m < k ∧ k < n ∧ Elig b τ u v k
    · set k0 := Nat.find hex with hk0
      obtain ⟨hmk, hkn, hek⟩ := Nat.find_spec hex
      have hgap : ∀ k ∈ Ico (m + 1) k0, recv b x τ u v k = 0 := by
        intro k hk
        rw [mem_Ico] at hk
        have : ¬ Elig b τ u v k := fun h ↦
          Nat.find_min hex (show k < k0 by omega) ⟨by omega, by omega, h⟩
        simp [recv, this]
      rw [← sum_Ico_consecutive _ (show m + 1 ≤ k0 by omega) hkn.le, sum_eq_zero hgap,
        zero_add]
      have hrest := ih (n - k0) (by omega) k0 rfl hkn hek
      obtain ⟨hsub, hsubm, hT⟩ := nest hs ht hmk hkn he hek
      obtain ⟨feas1, hLeq⟩ := hcase hT
      obtain ⟨feask, -, -⟩ := elig_step hx hs ht hkn hek
      have hle : H b x τ u v k0 ≤ B x (expo τ) (Rs b τ u v m) (m + 1) := by
        refine B_nest_le hx feas1 (fun t htm ↦ ?_) hmk feask
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 htm) with h | h
        · exact hsub t h
        · rw [h]
          show Rsrc b (sig τ u v k0) (mk τ u v k0) m ⊆ Rsrc b (sig τ u v m) (mk τ u v m) m
          rw [Rs_m hs ht]; exact hsubm
      rw [hLeq]
      linarith
    · push Not at hex
      have hz : ∀ k ∈ Ico (m + 1) n, recv b x τ u v k = 0 := by
        intro k hk
        rw [mem_Ico] at hk
        simp [recv, hex k (by omega) hk.2]
      rw [sum_eq_zero hz, add_zero]
      exact hLH

/-- Section 6: every target receives at most its own weight. -/
lemma balance_target : ∑ m ∈ range n, recv b x τ u v m ≤ W x τ := by
  classical
  by_cases hex : ∃ k, k < n ∧ Elig b τ u v k
  · set k0 := Nat.find hex
    obtain ⟨hkn, hek⟩ := Nat.find_spec hex
    have hgap : ∀ k ∈ Ico 0 k0, recv b x τ u v k = 0 := by
      intro k hk
      rw [mem_Ico] at hk
      have : ¬ Elig b τ u v k := fun h ↦ Nat.find_min hex hk.2 ⟨by omega, h⟩
      simp [recv, this]
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k0) hkn.le, sum_eq_zero hgap,
      zero_add]
    obtain ⟨feask, -, -⟩ := elig_step hx hs ht hkn hek
    calc ∑ k ∈ Ico k0 n, recv b x τ u v k ≤ H b x τ u v k0 := balance_from hx hs ht k0 hkn hek
      _ ≤ B x (expo τ) (Rs b τ u v k0) 0 := B_le_of_le hx (Nat.zero_le _) feask
      _ = W x τ := by rw [B_zero, W]
  · push Not at hex
    rw [sum_eq_zero fun k hk ↦ by simp [recv, hex k (mem_range.1 hk)]]
    exact (mon_pos hx _).le

end Balance

end Stembridge2Row
