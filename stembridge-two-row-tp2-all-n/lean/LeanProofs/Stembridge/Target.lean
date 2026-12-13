import LeanProofs.Stembridge.Source

/-!
# Targets: reconstruction, nesting and the balance (Sections 5 and 6)

A *target* is `(τ, u, v)` with `minimalPeriod τ u = a` and `minimalPeriod τ v = b`; write
`U t = τ^t u`, `V t = τ^t v` (both as `X τ _ t`). For a time `m`, `sig τ u v m` swaps the heads of
`U m` and `V m`, and `mk τ u v m = sig^{-m}(U m)` is the rewound mark: this is the only source that
can send a portion to the target at time `m`. `Elig` says that it is a source and that `m` is at
most its first crossing.

* `recon_X`, `recon_Y` : Lemma 5.1.
* `sandwich_lt`, `sandwich_gt` : (5.1) of Lemma 5.2.
* `nest` : Lemma 5.2 (1), (2).
* `balance_target` : Section 6, every target receives at most its own weight.
-/

open Finset Function

namespace Stembridge2Row

variable {n a b : ℕ}

/-- `σ_m`: `τ` with the heads of `U m` and `V m` swapped. -/
def sig (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) : Equiv.Perm (Fin n) :=
  τ * Equiv.swap (X τ u m) (X τ v m)

/-- The rewound mark `σ_m^{-m}(U m)`. -/
def mk (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) : Fin n :=
  ((sig τ u v m) ^ m)⁻¹ (X τ u m)

/-- The formula of Lemma 5.1 for `X^{(m)}_t`. -/
def recX (a : ℕ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m t : ℕ) : Fin n :=
  if m - t < a then X τ u t else X τ v (t + a)

/-- The formula of Lemma 5.1 for `Y^{(m)}_t`. -/
def recY (b : ℕ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m t : ℕ) : Fin n :=
  if m - t < b then X τ v t else X τ u (t + b)

/-- `(τ, u, v)` is a target: `u` on the `a`-cycle and `v` on the `b`-cycle. -/
structure IsTarget (a b : ℕ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) : Prop where
  hu : minimalPeriod τ u = a
  hv : minimalPeriod τ v = b

/-- Time `m` is eligible for the target. -/
def Elig (b : ℕ) (τ : Equiv.Perm (Fin n)) (u v : Fin n) (m : ℕ) : Prop :=
  IsSource (sig τ u v m) (mk τ u v m) ∧ m ≤ fc b (sig τ u v m) (mk τ u v m)

lemma recX_of_lt {τ : Equiv.Perm (Fin n)} {u v : Fin n} {m t : ℕ} (h : m - t < a) :
    recX a τ u v m t = X τ u t := if_pos h

lemma recX_of_ge {τ : Equiv.Perm (Fin n)} {u v : Fin n} {m t : ℕ} (h : ¬ m - t < a) :
    recX a τ u v m t = X τ v (t + a) := if_neg h

lemma recY_of_lt {τ : Equiv.Perm (Fin n)} {u v : Fin n} {m t : ℕ} (h : m - t < b) :
    recY b τ u v m t = X τ v t := if_pos h

lemma recY_of_ge {τ : Equiv.Perm (Fin n)} {u v : Fin n} {m t : ℕ} (h : ¬ m - t < b) :
    recY b τ u v m t = X τ u (t + b) := if_neg h

/-- Two sequences that agree at `m` and follow the same permutation agree up to `m`. -/
lemma eq_of_follow (σ : Equiv.Perm (Fin n)) (f g : ℕ → Fin n) (m : ℕ) (hm : f m = g m)
    (hf : ∀ t < m, f (t + 1) = σ (f t)) (hg : ∀ t < m, g (t + 1) = σ (g t)) :
    ∀ t ≤ m, f t = g t := by
  intro t ht
  suffices H : ∀ d t, t + d = m → f t = g t from H (m - t) t (by omega)
  intro d
  induction d with
  | zero => intro t h; rw [Nat.add_zero] at h; subst h; exact hm
  | succ d ih =>
    intro t h
    have h1 := ih (t + 1) (by omega)
    rw [hf t (by omega), hg t (by omega)] at h1
    exact σ.injective h1

section Facts

variable {τ : Equiv.Perm (Fin n)} {u v : Fin n} (hs : Shape a b n) (ht : IsTarget a b τ u v)
include hs ht

lemma U_ne_V (s t : ℕ) : X τ u s ≠ X τ v t :=
  orbits_disjoint (by rw [ht.hu, ht.hv]; exact (Nat.ne_of_lt hs.hba).symm) s t

omit hs in
lemma U_per (t : ℕ) : X τ u (t + a) = X τ u t := pow_add_period ht.hu t

omit hs in
lemma V_per (t : ℕ) : X τ v (t + b) = X τ v t := pow_add_period ht.hv t

omit hs in
lemma U_ne {s t : ℕ} (hts : t < s) (hst : s < t + a) : X τ u s ≠ X τ u t := fun h ↦ by
  have := pow_inj_of_lt ht.hu hts.le hst h; omega

omit hs in
lemma V_ne {s t : ℕ} (hts : t < s) (hst : s < t + b) : X τ v s ≠ X τ v t := fun h ↦ by
  have := pow_inj_of_lt ht.hv hts.le hst h; omega

omit hs ht in
lemma sig_of_ne {m : ℕ} {z : Fin n} (h1 : z ≠ X τ u m) (h2 : z ≠ X τ v m) :
    sig τ u v m z = τ z := by
  simp [sig, Equiv.swap_apply_of_ne_of_ne h1 h2]

omit hs ht in
lemma sig_U (m : ℕ) : sig τ u v m (X τ u m) = X τ v (m + 1) := by
  simp [sig, X_succ]

omit hs ht in
lemma sig_V (m : ℕ) : sig τ u v m (X τ v m) = X τ u (m + 1) := by
  simp [sig, X_succ]

lemma sig_recX {m t : ℕ} (hm : m < n) (htm : t < m) :
    sig τ u v m (recX a τ u v m t) = recX a τ u v m (t + 1) := by
  have hn := hs.hn
  by_cases h1 : m - t < a
  · rw [recX_of_lt h1, recX_of_lt (show m - (t + 1) < a by omega),
      sig_of_ne (U_ne ht htm (by omega)).symm (U_ne_V hs ht t m), X_succ]
  · rw [recX_of_ge h1]
    by_cases h2 : m - (t + 1) < a
    · rw [recX_of_lt h2, show t + a = m by omega, sig_V, show m + 1 = (t + 1) + a by omega,
        U_per ht]
    · rw [recX_of_ge h2, sig_of_ne (U_ne_V hs ht m (t + a)).symm
        (V_ne ht (s := m) (t := t + a) (by omega) (by omega)).symm, ← X_succ,
        show t + 1 + a = t + a + 1 by omega]

lemma sig_recY {m t : ℕ} (hm : m < n) (htm : t < m) :
    sig τ u v m (recY b τ u v m t) = recY b τ u v m (t + 1) := by
  have hn := hs.hn
  by_cases h1 : m - t < b
  · rw [recY_of_lt h1, recY_of_lt (show m - (t + 1) < b by omega),
      sig_of_ne (U_ne_V hs ht m t).symm (V_ne ht htm (by omega)).symm, X_succ]
  · rw [recY_of_ge h1]
    by_cases h2 : m - (t + 1) < b
    · rw [recY_of_lt h2, show t + b = m by omega, sig_U, show m + 1 = (t + 1) + b by omega,
        V_per ht]
    · rw [recY_of_ge h2, sig_of_ne (U_ne ht (s := m) (t := t + b) (by omega) (by omega)).symm
        (U_ne_V hs ht (t + b) m), ← X_succ, show t + 1 + b = t + b + 1 by omega]

omit hs ht in
lemma X_mk_m (m : ℕ) : X (sig τ u v m) (mk τ u v m) m = X τ u m := by
  simp [X, mk]

/-- `σ_m^j (U m) = V (m + j)` for `1 ≤ j ≤ b`. -/
lemma sig_pow_U (m : ℕ) :
    ∀ j, 1 ≤ j → j ≤ b → ((sig τ u v m) ^ j) (X τ u m) = X τ v (m + j) := by
  intro j hj1 hjb
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [sig_U]
    · rw [pow_succ', Equiv.Perm.mul_apply, ih hj (by omega),
        sig_of_ne (U_ne_V hs ht m (m + j)).symm (V_ne ht (by omega) (by omega)), ← X_succ,
        add_assoc]

lemma Y_mk_m (m : ℕ) : Y b (sig τ u v m) (mk τ u v m) m = X τ v m := by
  have h := sig_pow_U hs ht m b hs.hb le_rfl
  rw [V_per ht] at h
  rw [Y, add_comm, pow_add, Equiv.Perm.mul_apply, ← h]
  congr 1
  exact X_mk_m m

/-- Lemma 5.1, first formula. -/
lemma recon_X {m : ℕ} (hm : m < n) :
    ∀ t ≤ m, X (sig τ u v m) (mk τ u v m) t = recX a τ u v m t :=
  eq_of_follow (sig τ u v m) _ _ m
    (by rw [X_mk_m, recX_of_lt (by have := hs.hba; omega)])
    (fun t _ ↦ X_succ _ _ t) (fun t htm ↦ (sig_recX hs ht hm htm).symm)

/-- Lemma 5.1, second formula. -/
lemma recon_Y {m : ℕ} (hm : m < n) :
    ∀ t ≤ m, Y b (sig τ u v m) (mk τ u v m) t = recY b τ u v m t :=
  eq_of_follow (sig τ u v m) _ _ m
    (by rw [Y_mk_m hs ht, recY_of_lt (by have := hs.hb; omega)])
    (fun t _ ↦ Y_succ _ _ t) (fun t htm ↦ (sig_recY hs ht hm htm).symm)

omit hs ht in
lemma X_mk_succ (m : ℕ) : X (sig τ u v m) (mk τ u v m) (m + 1) = X τ v (m + 1) := by
  rw [X_succ, X_mk_m, sig_U]

lemma Y_mk_succ (m : ℕ) : Y b (sig τ u v m) (mk τ u v m) (m + 1) = X τ u (m + 1) := by
  rw [Y_succ, Y_mk_m hs ht, sig_V]

/-- The rectangle of step `m` of `σ_m`. -/
lemma Rs_m (m : ℕ) : Rsrc b (sig τ u v m) (mk τ u v m) m =
    rect (X τ u m) (X τ v m) (X τ u (m + 1)) (X τ v (m + 1)) := by
  rw [Rsrc, X_mk_m, Y_mk_m hs ht, X_mk_succ, Y_mk_succ hs ht, rect_swap_heads]

/-- For eligible `m`, the orientation is constant up to `m`. -/
lemma elig_order {m : ℕ} (hm : m < n) (he : Elig b τ u v m) :
    ∀ t ≤ m, ((recX a τ u v m t).val < (recY b τ u v m t).val ↔
      (X τ u m).val < (X τ v m).val) := by
  intro t htm
  have h1 := ord_iff_of_le_fc (b := b) (σ := sig τ u v m) (i := mk τ u v m)
    (htm.trans he.2)
  have h2 := ord_iff_of_le_fc (b := b) (σ := sig τ u v m) (i := mk τ u v m) he.2
  simp only [Ord, recon_X hs ht hm t htm, recon_Y hs ht hm t htm, X_mk_m, Y_mk_m hs ht] at h1 h2
  exact h1.trans h2.symm

/-- (5.1) when `U m < V m`. -/
lemma sandwich_lt {m : ℕ} (hm : m < n) (he : Elig b τ u v m)
    (hlt : (X τ u m).val < (X τ v m).val) :
    ∀ t ≤ m, (X τ u t).val ≤ (recX a τ u v m t).val ∧ (recY b τ u v m t).val ≤ (X τ v t).val ∧
      (X τ u t).val < (X τ v t).val := by
  have ha := hs.hba
  have hb := hs.hb
  suffices H : ∀ d, ∀ t, m - t = d → t ≤ m →
      (X τ u t).val ≤ (recX a τ u v m t).val ∧ (recY b τ u v m t).val ≤ (X τ v t).val ∧
      (X τ u t).val < (X τ v t).val from fun t htm ↦ H _ t rfl htm
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t hd htm
    have hord := (elig_order hs ht hm he t htm).2 hlt
    have hX : (X τ u t).val ≤ (recX a τ u v m t).val := by
      by_cases h1 : m - t < a
      · rw [recX_of_lt h1]
      · rw [recX_of_ge h1]
        have := (ih (m - (t + a)) (by omega) (t + a) rfl (by omega)).2.2
        rw [U_per ht] at this
        omega
    have hY : (recY b τ u v m t).val ≤ (X τ v t).val := by
      by_cases h1 : m - t < b
      · rw [recY_of_lt h1]
      · rw [recY_of_ge h1]
        have := (ih (m - (t + b)) (by omega) (t + b) rfl (by omega)).2.2
        rw [V_per ht] at this
        omega
    exact ⟨hX, hY, by omega⟩

/-- (5.1) when `U m > V m`. -/
lemma sandwich_gt {m : ℕ} (hm : m < n) (he : Elig b τ u v m)
    (hgt : (X τ v m).val < (X τ u m).val) :
    ∀ t ≤ m, (recX a τ u v m t).val ≤ (X τ u t).val ∧ (X τ v t).val ≤ (recY b τ u v m t).val ∧
      (X τ v t).val < (X τ u t).val := by
  have ha := hs.hba
  have hb := hs.hb
  suffices H : ∀ d, ∀ t, m - t = d → t ≤ m →
      (recX a τ u v m t).val ≤ (X τ u t).val ∧ (X τ v t).val ≤ (recY b τ u v m t).val ∧
      (X τ v t).val < (X τ u t).val from fun t htm ↦ H _ t rfl htm
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t hd htm
    have hord : ¬ (recX a τ u v m t).val < (recY b τ u v m t).val :=
      fun h ↦ absurd ((elig_order hs ht hm he t htm).1 h) (by omega)
    have hX : (recX a τ u v m t).val ≤ (X τ u t).val := by
      by_cases h1 : m - t < a
      · rw [recX_of_lt h1]
      · rw [recX_of_ge h1]
        have := (ih (m - (t + a)) (by omega) (t + a) rfl (by omega)).2.2
        rw [U_per ht] at this
        omega
    have hY : (X τ v t).val ≤ (recY b τ u v m t).val := by
      by_cases h1 : m - t < b
      · rw [recY_of_lt h1]
      · rw [recY_of_ge h1]
        have := (ih (m - (t + b)) (by omega) (t + b) rfl (by omega)).2.2
        rw [V_per ht] at this
        omega
    have hne : (recX a τ u v m t).val ≠ (recY b τ u v m t).val := by
      rw [← recon_X hs ht hm t htm, ← recon_Y hs ht hm t htm]
      exact fun h ↦ X_ne_Y hs he.1 t (Fin.ext h)
    exact ⟨hX, hY, by omega⟩

/-- Lemma 5.2: nesting. For eligible `m < m'`, the step-`t` rectangles of the source rebuilt at
`m'` lie inside those of the source rebuilt at `m` for `t < m`, the step-`m` rectangle lies in the
target's rectangle `T_m`, and step `m` of the target is uncrossed. -/
lemma nest {m m' : ℕ} (hmm : m < m') (hm' : m' < n) (he : Elig b τ u v m)
    (he' : Elig b τ u v m') :
    (∀ t < m, Rsrc b (sig τ u v m') (mk τ u v m') t ⊆ Rsrc b (sig τ u v m) (mk τ u v m) t) ∧
    Rsrc b (sig τ u v m') (mk τ u v m') m ⊆
      rect (X τ u m) (X τ v m) (X τ u (m + 1)) (X τ v (m + 1)) ∧
    ((X τ u m).val < (X τ v m).val ↔ (X τ u (m + 1)).val < (X τ v (m + 1)).val) := by
  have hm : m < n := hmm.trans hm'
  have hRs : ∀ k, k < n → ∀ t < k, Rsrc b (sig τ u v k) (mk τ u v k) t =
      rect (recX a τ u v k t) (recY b τ u v k t) (recX a τ u v k (t + 1))
        (recY b τ u v k (t + 1)) := by
    intro k hk t htk
    rw [Rsrc, recon_X hs ht hk t htk.le, recon_Y hs ht hk t htk.le,
      recon_X hs ht hk (t + 1) htk, recon_Y hs ht hk (t + 1) htk]
  have hne' : (X τ u m').val ≠ (X τ v m').val := fun h ↦ U_ne_V hs ht m' m' (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · have S' := sandwich_lt hs ht hm' he' hlt'
    have hlt : (X τ u m).val < (X τ v m).val := (S' m hmm.le).2.2
    have S := sandwich_lt hs ht hm he hlt
    have O := elig_order hs ht hm he
    have O' := elig_order hs ht hm' he'
    have hXle : ∀ t ≤ m, (recX a τ u v m t).val ≤ (recX a τ u v m' t).val := by
      intro t htm
      by_cases h1 : m - t < a
      · rw [recX_of_lt h1]; exact (S' t (by omega)).1
      · rw [recX_of_ge h1, recX_of_ge (show ¬ m' - t < a by omega)]
    have hYle : ∀ t ≤ m, (recY b τ u v m' t).val ≤ (recY b τ u v m t).val := by
      intro t htm
      by_cases h1 : m - t < b
      · rw [recY_of_lt h1]; exact (S' t (by omega)).2.1
      · rw [recY_of_ge h1, recY_of_ge (show ¬ m' - t < b by omega)]
    refine ⟨fun t htm ↦ ?_, ?_, ?_⟩
    · rw [hRs m' hm' t (by omega), hRs m hm t htm]
      have := hXle t htm.le; have := hYle t htm.le
      have := hXle (t + 1) htm; have := hYle (t + 1) htm
      have := (O t htm.le).2 hlt; have := (O (t + 1) htm).2 hlt
      have := (O' t (by omega)).2 hlt'; have := (O' (t + 1) (by omega)).2 hlt'
      exact rect_subset (by omega) (by omega) (by omega) (by omega)
    · rw [hRs m' hm' m hmm]
      have := S' m hmm.le; have := S' (m + 1) hmm
      have := (O' m hmm.le).2 hlt'; have := (O' (m + 1) hmm).2 hlt'
      exact rect_subset (by omega) (by omega) (by omega) (by omega)
    · have := (S' (m + 1) hmm).2.2
      exact ⟨fun _ ↦ this, fun _ ↦ hlt⟩
  · have S' := sandwich_gt hs ht hm' he' hgt'
    have hgt : (X τ v m).val < (X τ u m).val := (S' m hmm.le).2.2
    have S := sandwich_gt hs ht hm he hgt
    have O := elig_order hs ht hm he
    have O' := elig_order hs ht hm' he'
    have hXle : ∀ t ≤ m, (recX a τ u v m' t).val ≤ (recX a τ u v m t).val := by
      intro t htm
      by_cases h1 : m - t < a
      · rw [recX_of_lt h1]; exact (S' t (by omega)).1
      · rw [recX_of_ge h1, recX_of_ge (show ¬ m' - t < a by omega)]
    have hYle : ∀ t ≤ m, (recY b τ u v m t).val ≤ (recY b τ u v m' t).val := by
      intro t htm
      by_cases h1 : m - t < b
      · rw [recY_of_lt h1]; exact (S' t (by omega)).2.1
      · rw [recY_of_ge h1, recY_of_ge (show ¬ m' - t < b by omega)]
    refine ⟨fun t htm ↦ ?_, ?_, ?_⟩
    · rw [hRs m' hm' t (by omega), hRs m hm t htm]
      have := hXle t htm.le; have := hYle t htm.le
      have := hXle (t + 1) htm; have := hYle (t + 1) htm
      have := (O t htm.le).1; have := (O (t + 1) htm).1
      have := (O' t (by omega)).1; have := (O' (t + 1) (by omega)).1
      exact rect_subset (by omega) (by omega) (by omega) (by omega)
    · rw [hRs m' hm' m hmm]
      have := S' m hmm.le; have := S' (m + 1) hmm
      have := (O' m hmm.le).1; have := (O' (m + 1) hmm).1
      exact rect_subset (by omega) (by omega) (by omega) (by omega)
    · have := (S' (m + 1) hmm).2.2
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩

end Facts

end Stembridge2Row
