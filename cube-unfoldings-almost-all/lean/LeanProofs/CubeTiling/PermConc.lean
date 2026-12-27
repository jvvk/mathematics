import LeanProofs.CubeTiling.Dumas.Transfer
import Mathlib

/-!
# Concentration for a uniform random permutation

`perm_mgf`: if exchanging two values of a permutation of `n` points changes `f` by at most `c`, then
the centred exponential moment of `f` is at most `exp (2 n c²)`. Induction on `n`: reveal the image
of the first point. This is the bounded difference inequality (4.1) for random bijections and, by
taking images of a fixed set, for random subsets of given size.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset Real RandomTree RandomTree.Colour

/-- The uniform law on a nonempty finite type. -/
noncomputable def unif (A : Type) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  pos _ := by positivity
  total := by simp

theorem mean_unif {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean (unif A) f = (∑ a, f a) / Fintype.card A := by
  simp [mean, unif, ← Finset.mul_sum, div_eq_inv_mul]

theorem mean_unif_equiv {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) : mean (unif A) (fun a => f (e a)) = mean (unif B) f := by
  rw [mean_unif, mean_unif, Fintype.card_congr e, e.sum_comp]

theorem mean_unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A × B → ℝ) :
    mean (unif (A × B)) f = mean (unif A) fun a => mean (unif B) fun b => f (a, b) := by
  simp only [mean_unif, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul,
    ← Finset.sum_div, div_div]
  rw [mul_comm]

/-- Exchanging two values changes `f` by at most `c`. -/
def SwapLip {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) (c : ℝ) : Prop :=
  ∀ σ i j, |f (σ * Equiv.swap i j) - f σ| ≤ c

theorem SwapLip.left {n : ℕ} {f : Equiv.Perm (Fin n) → ℝ} {c : ℝ} (h : SwapLip f c)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : |f (Equiv.swap i j * σ) - f σ| ≤ c := by
  have : Equiv.swap i j * σ = σ * Equiv.swap (σ⁻¹ i) (σ⁻¹ j) := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp
  rw [this]; exact h _ _ _

theorem perm_mgf {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) {c : ℝ} (h : SwapLip f c) :
    mean (unif (Equiv.Perm (Fin n))) (fun σ => exp (f σ - mean (unif _) f)) ≤
      exp (n * (2 * c ^ 2)) := by
  induction n with
  | zero =>
    have : ∀ σ, f σ = mean (unif _) f := by
      intro σ
      rw [mean_unif, Fintype.sum_unique, Subsingleton.elim σ default]; simp
    have h0 : (fun σ => exp (f σ - mean (unif _) f)) = fun _ => 1 :=
      funext fun σ => by rw [← this σ, sub_self, exp_zero]
    rw [h0, constant]; simp
  | succ n ih =>
    let e := (Equiv.Perm.decomposeFin (n := n)).symm
    let g : Fin (n + 1) → Equiv.Perm (Fin n) → ℝ := fun p σ => f (e (p, σ))
    let m : Fin (n + 1) → ℝ := fun p => mean (unif _) (g p)
    have hm : mean (unif _) f = mean (unif _) m := by
      rw [← mean_unif_equiv e f, mean_unif_prod]
    have hg : ∀ p, SwapLip (g p) c := by
      intro p σ i j
      have : e (p, σ * Equiv.swap i j) = e (p, σ) * Equiv.swap i.succ j.succ := by
        ext x
        refine Fin.cases ?_ (fun x => ?_) x
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm]
          simp [e]
        · have : Equiv.swap i.succ j.succ x.succ = (Equiv.swap i j x).succ := by
            simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl
          simp [e, this]
      simp only [g, this]
      exact h _ _ _
    have hgap : ∀ p q, |m p - m q| ≤ 2 * c := by
      intro p q
      refine mean_gap fun σ => ?_
      have hpq : e (p, σ) = Equiv.swap 0 p * (Equiv.swap 0 q * e (q, σ)) := by
        ext x
        refine Fin.cases ?_ (fun x => ?_) x <;> simp [e]
      have h1 := h.left (Equiv.swap 0 q * e (q, σ)) 0 p
      have h2 := h.left (e (q, σ)) 0 q
      rw [← hpq] at h1
      calc |g p σ - g q σ| ≤ _ := abs_sub_le _ (f (Equiv.swap 0 q * e (q, σ))) _
        _ ≤ 2 * c := by simp only [g]; linarith
    have hs := symmetrize (unif (Fin (n + 1))) (f := m) hgap
    rw [← mean_unif_equiv e, mean_unif_prod]
    calc mean (unif (Fin (n + 1))) (fun p => mean (unif _) fun σ =>
          exp (f (e (p, σ)) - mean (unif _) f))
        = mean (unif _) (fun p => exp (m p - mean (unif _) m) *
            mean (unif _) (fun σ => exp (g p σ - m p))) := by
          congr 1; funext p
          rw [← RandomTree.Colour.mul]; congr 1; funext σ
          rw [← exp_add, hm]; congr 1; simp only [g]; ring
      _ ≤ mean (unif _) (fun p => exp (n * (2 * c ^ 2)) * exp (m p - mean (unif _) m)) := by
          refine mono _ fun p => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (ih (g p) (hg p)) (exp_pos _).le
      _ ≤ exp (n * (2 * c ^ 2)) * exp ((2 * c) ^ 2 / 2) := by
          rw [RandomTree.Colour.mul]
          exact mul_le_mul_of_nonneg_left hs (exp_pos _).le
      _ = exp ((n + 1 : ℕ) * (2 * c ^ 2)) := by
          rw [← exp_add]; congr 1; push_cast; ring

/-- Two-sided tail bound for a uniform permutation of `n ≥ 1` points. -/
theorem perm_tail {n : ℕ} (hn : 0 < n) (f : Equiv.Perm (Fin n) → ℝ) {c : ℝ} (hc : 0 < c)
    (h : SwapLip f c) {b : ℝ} (hb : 0 ≤ b) :
    prob (unif (Equiv.Perm (Fin n))) (fun σ => b ≤ |f σ - mean (unif _) f|) ≤
      2 * exp (-(b ^ 2 / (8 * n * c ^ 2))) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := b / (4 * n * c ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have key : ∀ s : ℝ, |s| = t → mean (unif (Equiv.Perm (Fin n)))
      (fun σ => exp (s * (f σ - mean (unif _) f))) ≤ exp (n * (2 * (t * c) ^ 2)) := by
    intro s hs
    have h1 : SwapLip (fun σ => s * f σ) (t * c) := by
      intro σ i j
      rw [← mul_sub, abs_mul, hs]
      exact mul_le_mul_of_nonneg_left (h σ i j) ht0
    have h2 := perm_mgf _ h1
    simpa only [RandomTree.Colour.mul, ← mul_sub] using h2
  have hp : mean (unif (Equiv.Perm (Fin n))) (fun σ => if b ≤ |f σ - mean (unif _) f| then 1 else 0)
      ≤ mean (unif _) (fun σ => exp (-(t * b)) * (exp (t * (f σ - mean (unif _) f)) +
        exp (-t * (f σ - mean (unif _) f)))) := by
    refine mono _ fun σ => ?_
    split_ifs with hσ
    · rw [mul_add, ← exp_add, ← exp_add]
      rcases le_abs.1 hσ with h' | h'
      · have : (1 : ℝ) ≤ exp (-(t * b) + t * (f σ - mean (unif _) f)) := by
          rw [one_le_exp_iff]; nlinarith
        linarith [exp_pos (-(t * b) + -t * (f σ - mean (unif _) f))]
      · have : (1 : ℝ) ≤ exp (-(t * b) + -t * (f σ - mean (unif _) f)) := by
          rw [one_le_exp_iff]; nlinarith
        linarith [exp_pos (-(t * b) + t * (f σ - mean (unif _) f))]
    · positivity
  unfold prob
  refine (le_of_eq (by congr)).trans (hp.trans ?_)
  rw [RandomTree.Colour.mul, RandomTree.Colour.add]
  have k1 := key t (abs_of_nonneg ht0)
  have k2 := key (-t) (by rw [abs_neg, abs_of_nonneg ht0])
  calc _ ≤ exp (-(t * b)) * (exp (n * (2 * (t * c) ^ 2)) + exp (n * (2 * (t * c) ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add k1 k2) (exp_pos _).le
    _ = 2 * exp (-(t * b) + n * (2 * (t * c) ^ 2)) := by rw [exp_add]; ring
    _ = _ := by
        congr 2; rw [ht]; field_simp; ring

end CubeTiling
