import LeanProofs.Stembridge.Basic

/-!
# Normalised weights and the swap lemma (Section 2 and Lemma 3.1)

`A x` is the matrix `A(q)_{ij} = ∏_{k<i, l<j} x_{kl}` of Section 2 (0-based indices). For a
permutation `σ`, `Nc σ c` and `Sc σ c` are `N_σ(k,l)` and `S_σ(k,l)`, and `W x σ` is the normalised
weight `∏ x^{min(N,S)}`. `wt_A_eq` proves `wt_{A(x)}(σ) = W_σ · κ` with `κ` independent of `σ`.
`W_swap` is Lemma 3.1.
-/

open Finset

namespace Stembridge2Row

variable {n : ℕ}

/-- `N_σ(k,l) = #{i ≤ k : σ i ≤ l}`. -/
def Nc (σ : Equiv.Perm (Fin n)) (c : Cut n) : ℕ :=
  #{i : Fin n | i.val ≤ c.1.val ∧ (σ i).val ≤ c.2.val}

/-- `S_σ(k,l) = #{i > k : σ i > l}`. -/
def Sc (σ : Equiv.Perm (Fin n)) (c : Cut n) : ℕ :=
  #{i : Fin n | c.1.val < i.val ∧ c.2.val < (σ i).val}

/-- Exponent of the normalised weight. -/
def expo (σ : Equiv.Perm (Fin n)) (c : Cut n) : ℕ := min (Nc σ c) (Sc σ c)

/-- The normalised weight `W_σ = ∏ x^{min(N_σ, S_σ)}`. -/
noncomputable def W (x : Cut n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := mon x (expo σ)

/-- The rectangle of cuts determined by two arrows `u → u'`, `v → v'`:
`[min u v, max u v) × [min u' v', max u' v')`. -/
def rect (u v u' v' : Fin n) : Finset (Cut n) :=
  {c | min u.val v.val ≤ c.1.val ∧ c.1.val < max u.val v.val ∧
       min u'.val v'.val ≤ c.2.val ∧ c.2.val < max u'.val v'.val}

lemma rect_swap_heads (u v u' v' : Fin n) : rect u v u' v' = rect u v v' u' := by
  ext c; simp [rect, min_comm, max_comm]

lemma rect_swap_tails (u v u' v' : Fin n) : rect u v u' v' = rect v u u' v' := by
  ext c; simp [rect, min_comm, max_comm]

/-- Containment of rectangles from containment of the two intervals. -/
lemma rect_subset {u v u' v' p q p' q' : Fin n}
    (h1 : min p.val q.val ≤ min u.val v.val) (h2 : max u.val v.val ≤ max p.val q.val)
    (h3 : min p'.val q'.val ≤ min u'.val v'.val) (h4 : max u'.val v'.val ≤ max p'.val q'.val) :
    rect u v u' v' ⊆ rect p q p' q' := by
  intro c hc
  simp only [rect, mem_filter, mem_univ, true_and] at hc ⊢
  omega

/-- The weight `wt_M(σ) = ∏_i M_{i σ(i)}`. -/
def wt {R : Type*} [CommMonoid R] (M : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) : R :=
  ∏ i, M i (σ i)

/-- The parametrised matrix `A(x)_{ij} = ∏_{k<i, l<j} x_{kl}`. -/
noncomputable def A (x : Cut n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ∏ c ∈ (univ.filter fun c : Cut n ↦ c.1.val < i.val ∧ c.2.val < j.val), x c

lemma wt_A (x : Cut n → ℝ) (σ : Equiv.Perm (Fin n)) : wt (A x) σ = mon x (Sc σ) := by
  unfold wt A mon Sc
  simp_rw [prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun c _ ↦ ?_
  rw [← prod_filter, prod_const]

private lemma card_perm_le (σ : Equiv.Perm (Fin n)) (l : Fin n) :
    #{i : Fin n | (σ i).val ≤ l.val} = l.val + 1 := by
  have : (univ.filter fun i : Fin n ↦ (σ i).val ≤ l.val) =
      (Iic l).map σ.symm.toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_Iic, Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨σ i, Fin.le_def.2 h, by simp⟩
    · rintro ⟨j, hj, rfl⟩; simpa using Fin.le_def.1 hj
  rw [this, card_map, Fin.card_Iic]

private lemma card_gt (k : Fin n) : #{i : Fin n | k.val < i.val} = n - 1 - k.val := by
  have : (univ.filter fun i : Fin n ↦ k.val < i.val) = Ioi k := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_Ioi]; exact Fin.lt_def.symm
  rw [this, Fin.card_Ioi]

/-- `S_σ - N_σ = n - k - l` (0-based: `S + (l+1) = N + (n-1-k)`). -/
lemma Sc_add (σ : Equiv.Perm (Fin n)) (c : Cut n) :
    Sc σ c + (c.2.val + 1) = Nc σ c + (n - 1 - c.1.val) := by
  set T := #{i : Fin n | c.1.val < i.val ∧ ¬ c.2.val < (σ i).val}
  have h1 : Sc σ c + T = n - 1 - c.1.val := by
    rw [← card_gt c.1, Sc, ← card_filter_add_card_filter_not
      (s := univ.filter fun i : Fin n ↦ c.1.val < i.val) (p := fun i ↦ c.2.val < (σ i).val)]
    simp only [filter_filter, T]
  have h2 : Nc σ c + T = c.2.val + 1 := by
    rw [← card_perm_le σ c.2, Nc, ← card_filter_add_card_filter_not
      (s := univ.filter fun i : Fin n ↦ (σ i).val ≤ c.2.val) (p := fun i ↦ i.val ≤ c.1.val)]
    simp only [filter_filter, T]
    congr 2
    · ext i; simp [and_comm]
    · ext i; simp only [mem_filter, mem_univ, true_and]; omega
  omega

/-- The normalising exponent, independent of `σ`. -/
def dd (n : ℕ) (c : Cut n) : ℕ := (n - 1 - c.1.val) - (c.2.val + 1)

lemma Sc_eq_expo_add (σ : Equiv.Perm (Fin n)) (c : Cut n) : Sc σ c = expo σ c + dd n c := by
  have := Sc_add σ c
  simp only [expo, dd]
  omega

/-- Section 2: `wt_{A(x)}(σ) = W_σ · κ` with `κ = mon x dd` independent of `σ`. -/
lemma wt_A_eq (x : Cut n → ℝ) (σ : Equiv.Perm (Fin n)) : wt (A x) σ = W x σ * mon x (dd n) := by
  rw [wt_A, W, ← mon_add]
  congr 1
  funext c
  exact Sc_eq_expo_add σ c

/-- Swapping the images of `u` and `v` changes a sum over arrows in a controlled way. -/
private lemma sum_swap (g : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) {u v : Fin n}
    (huv : u ≠ v) :
    (∑ i, g i ((σ * Equiv.swap u v) i)) + g u (σ u) + g v (σ v) =
      (∑ i, g i (σ i)) + g u (σ v) + g v (σ u) := by
  have hv : v ∈ univ.erase u := mem_erase.2 ⟨huv.symm, mem_univ v⟩
  have hrest : ∑ i ∈ (univ.erase u).erase v, g i ((σ * Equiv.swap u v) i) =
      ∑ i ∈ (univ.erase u).erase v, g i (σ i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [mem_erase] at hi
    simp [Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
  rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ hv,
    ← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ hv, hrest]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

lemma Nc_eq_sum (σ : Equiv.Perm (Fin n)) (c : Cut n) :
    Nc σ c = ∑ i, if i.val ≤ c.1.val ∧ (σ i).val ≤ c.2.val then 1 else 0 := by
  rw [Nc, card_filter]

lemma Sc_eq_sum (σ : Equiv.Perm (Fin n)) (c : Cut n) :
    Sc σ c = ∑ i, if c.1.val < i.val ∧ c.2.val < (σ i).val then 1 else 0 := by
  rw [Sc, card_filter]

/-- Lemma 3.1, exponent form. If `τ = σ ∘ (u v)` has an uncrossed pair at `u, v` (so `σ` has a
crossing pair there), then `N` and `S` both rise by one exactly on the rectangle. -/
lemma expo_swap (σ : Equiv.Perm (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (hunc : u.val < v.val ↔ (σ v).val < (σ u).val) (c : Cut n) :
    expo (σ * Equiv.swap u v) c = expo σ c + ind (rect u v (σ u) (σ v)) c := by
  have huv' : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have hs : (σ u).val ≠ (σ v).val := fun h ↦ huv (σ.injective (Fin.ext h))
  have hN := sum_swap (fun i j ↦ if i.val ≤ c.1.val ∧ j.val ≤ c.2.val then 1 else 0) σ huv
  have hS := sum_swap (fun i j ↦ if c.1.val < i.val ∧ c.2.val < j.val then 1 else 0) σ huv
  rw [← Nc_eq_sum] at hN
  rw [← Sc_eq_sum] at hS
  rw [← Nc_eq_sum] at hN
  rw [← Sc_eq_sum] at hS
  simp only [expo, ind, rect, mem_filter, mem_univ, true_and]
  split_ifs at hN hS ⊢ <;> omega

/-- Lemma 3.1: `W_τ = W_σ · P(R)`. -/
lemma W_swap (x : Cut n → ℝ) (σ : Equiv.Perm (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (hunc : u.val < v.val ↔ (σ v).val < (σ u).val) :
    W x (σ * Equiv.swap u v) = W x σ * P x (rect u v (σ u) (σ v)) := by
  rw [W, W, ← mon_ind, ← mon_add]
  congr 1
  funext c
  exact expo_swap σ huv hunc c

end Stembridge2Row
