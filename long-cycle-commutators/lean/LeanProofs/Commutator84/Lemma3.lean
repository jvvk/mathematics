import LeanProofs.Commutator84.Labelled
import LeanProofs.Commutator84.Step1
import LeanProofs.Commutator84.Basic

/-!
# Lemma 3: `O_n = 2^{n+1} (n-1)! |F_n|`, with Goupil–Schaeffer cited

`GSHyp n` is Proposition 2 of the note (Goupil and Schaeffer; bijective proof by Chapuy, Féray and Fusy, Prop. 9),
stated for the labelled maps `BiL n I J` of `Labelled.lean`. It is a cited hypothesis, not proved here. The sum over
positive odd `r_j`, `s_k` with `a + b = n + 1` is taken with every entry at most `n`, which loses nothing: `b ≥ 1`
forces `r_j ≤ a ≤ n`.

The proof follows the note. Count `O_n` by labelling the cycles of `π` (`O_labelled`): averaging over the `ℓ!`
labellings, the signs `ε`, `δ` give `4^ℓ` (`card_const`), the sets `A`, `B` with odd parts `r_j`, `s_j` on the
cycles give `∏ C(i_j, r_j) C(i_j, s_j)` (`sum_subsets`), and the labelled permutations with sizes `I` number
`n! / ∏ i_j` (`count_comp`). On the other side (labelled) and `GSHyp` with `J = I`. The two agree term by term by
`choose_bridge`.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {n : ℕ}

/-- The vectors with entries in `0, …, n`. -/
def Pn (n ℓ : ℕ) : Finset (Fin ℓ → ℕ) := Fintype.piFinset fun _ => range (n + 1)

/-- The vectors of odd entries in `1, …, n`. -/
def oddv (n ℓ : ℕ) : Finset (Fin ℓ → ℕ) := (Pn n ℓ).filter fun r => ∀ j, Odd (r j)

/-- The tree count `(a-1)! (b-1)!` when `a + b = n + 1`. -/
def wAB (n a b : ℕ) : ℚ := if a + b = n + 1 then ((a - 1).factorial * (b - 1).factorial : ℕ) else 0

/-- **Goupil–Schaeffer** (Chapuy–Féray–Fusy, Prop. 9), as stated in the note: cited, not proved. -/
def GSHyp (n : ℕ) : Prop :=
  ∀ (ℓ m : ℕ) (I : Fin ℓ → ℕ) (J : Fin m → ℕ), I ∈ Comp n ℓ → J ∈ Comp n m →
    (2 : ℚ) ^ (n + 1) * BiL n I J = 2 ^ (ℓ + m) * n * ∑ r ∈ oddv n ℓ, ∑ s ∈ oddv n m,
      wAB n (∑ j, r j) (∑ k, s k) * ((∏ j, (1 / (r j : ℚ)) * ((I j - 1).choose (r j - 1) : ℚ)) *
        ∏ k, (1 / (s k : ℚ)) * ((J k - 1).choose (s k - 1) : ℚ))

/-- The `O_n` side for one labelled permutation of sizes `I`. -/
def Gs (n : ℕ) {ℓ : ℕ} (I : Fin ℓ → ℕ) : ℚ :=
  ∑ r ∈ oddv n ℓ, ∑ s ∈ oddv n ℓ, wAB n (∑ j, r j) (∑ j, s j) *
    ((∏ j, ((I j).choose (r j) : ℚ)) * ∏ j, ((I j).choose (s j) : ℚ))

/-- The weight of a profile `(r, s)` of `A` and `B` on the cycles: all parts odd, and `(a-1)!(b-1)!`. -/
def Phi2 (n : ℕ) {ℓ : ℕ} (r s : Fin ℓ → ℕ) : ℚ :=
  (if ∀ j, Odd (r j) then 1 else 0) * ((if ∀ j, Odd (s j) then 1 else 0) * wAB n (∑ j, r j) (∑ j, s j))

/-! ## Counting `O_n` by labelled cycles -/

lemma O_sum (n : ℕ) : (O n : ℚ) = ∑ π : Perm (Fin n), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    ∑ ε : Fin n → Bool, ∑ δ : Fin n → Bool,
      if Consistent (π, A, B, ε, δ) ∧ Good (π, A, B, ε, δ) then (wtE (π, A, B, ε, δ) : ℚ) else 0 := by
  rw [O, Finset.sum_filter]
  push_cast
  simp only [Fintype.sum_prod_type]

lemma inter_fib_eq (A : Finset (Fin n)) {ℓ : ℕ} (f : Fin n → Fin ℓ) (j : Fin ℓ) :
    A ∩ fib f j = A.filter fun x => f x = j := by
  ext x; simp [fib]

lemma card_eq_sum_parts (A : Finset (Fin n)) {ℓ : ℕ} (f : Fin n → Fin ℓ) :
    A.card = ∑ j, (A ∩ fib f j).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  simp only [inter_fib_eq]

lemma good_iff {π : Perm (Fin n)} {ℓ : ℕ} {f : Fin n → Fin ℓ} (hf : IsLab π f) (A B : Finset (Fin n))
    (ε δ : Fin n → Bool) :
    Good (π, A, B, ε, δ) ↔ (∀ j, Odd (A ∩ fib f j).card) ∧ (∀ j, Odd (B ∩ fib f j).card) := by
  unfold Good OddAt
  simp only [Tup.A, Tup.B, Tup.π, ← fib_eq_cyc hf]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> obtain ⟨x, rfl⟩ := hf.1 j
    exacts [(h x).1, (h x).2]
  · intro h x; exact ⟨h.1 _, h.2 _⟩

/-- For one labelled permutation, the sum over `A, B, ε, δ` is `4^ℓ Gs(I)`. -/
lemma per_lab {π : Perm (Fin n)} {ℓ : ℕ} {f : Fin n → Fin ℓ} (hf : IsLab π f) :
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ ε : Fin n → Bool, ∑ δ : Fin n → Bool,
      (if Consistent (π, A, B, ε, δ) ∧ Good (π, A, B, ε, δ) then (wtE (π, A, B, ε, δ) : ℚ) else 0) =
    4 ^ ℓ * Gs n (sizes f) := by
  have hpt : ∀ A B ε δ, (if Consistent (π, A, B, ε, δ) ∧ Good (π, A, B, ε, δ) then
      (wtE (π, A, B, ε, δ) : ℚ) else 0) =
      (if ∀ x, ε (π x) = ε x then 1 else 0) * ((if ∀ x, δ (π x) = δ x then 1 else 0) *
        Phi2 n (fun j => (A ∩ fib f j).card) (fun j => (B ∩ fib f j).card)) := by
    intro A B ε δ
    unfold Phi2
    simp only [good_iff hf]
    rw [← card_eq_sum_parts A f, ← card_eq_sum_parts B f]
    unfold Consistent wtE wAB
    simp only [Tup.A, Tup.B, Tup.π, Tup.ε, Tup.δ]
    by_cases h1 : ∀ x, ε (π x) = ε x <;> by_cases h2 : ∀ x, δ (π x) = δ x <;>
      by_cases h3 : A.card + B.card = n + 1 <;> by_cases h4 : ∀ j, Odd (A ∩ fib f j).card <;>
      by_cases h5 : ∀ j, Odd (B ∩ fib f j).card <;> simp [h1, h2, h3, h4, h5]
  simp only [hpt]
  have hε : ∑ ε : Fin n → Bool, (if ∀ x, ε (π x) = ε x then (1 : ℚ) else 0) = 2 ^ ℓ := by
    rw [Finset.sum_boole]
    norm_cast
    convert card_const hf
  have hed : ∀ X : ℚ, ∑ ε : Fin n → Bool, ∑ δ : Fin n → Bool, (if ∀ x, ε (π x) = ε x then (1 : ℚ) else 0) *
      ((if ∀ x, δ (π x) = δ x then (1 : ℚ) else 0) * X) = 4 ^ ℓ * X := by
    intro X
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hε]
    rw [show (4 : ℚ) ^ ℓ = 2 ^ ℓ * 2 ^ ℓ by rw [← mul_pow]; norm_num]
    ring
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hed _]
  simp only [← Finset.mul_sum]
  congr 1
  have hN : Fintype.card (Fin n) ≤ n := by simp
  rw [Finset.sum_congr rfl fun A _ => sum_subsets f n hN (Phi2 n fun j => (A ∩ fib f j).card), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ => by
    rw [sum_subsets f n hN (fun r => Phi2 n r s)]]
  unfold Gs oddv
  simp only [Pn, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter]
  split_ifs with hr
  · refine Finset.sum_congr rfl fun s _ => ?_
    unfold Phi2
    simp only [hr, implies_true, ↓reduceIte, one_mul]
    split_ifs <;> ring
  · refine Finset.sum_eq_zero fun s _ => ?_
    unfold Phi2
    simp [hr]

/-- The labelled permutations of `[n]` with cycle sizes `I`. -/
def Nlab (n : ℕ) {ℓ : ℕ} (I : Fin ℓ → ℕ) : ℕ := ∑ π : Perm (Fin n), ((labs π ℓ).filter fun f => sizes f = I).card

/-- **`O_n` by labelled cycles** (the first display of the proof of Lemma 3). -/
theorem O_labelled (n : ℕ) :
    (O n : ℚ) = ∑ ℓ ∈ range (n + 1), ((4 : ℚ) ^ ℓ / ℓ.factorial) * ∑ I ∈ Comp n ℓ, (Nlab n I : ℚ) * Gs n I := by
  rw [O_sum]
  have hπ : ∀ π : Perm (Fin n), (∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ ε : Fin n → Bool,
      ∑ δ : Fin n → Bool, (if Consistent (π, A, B, ε, δ) ∧ Good (π, A, B, ε, δ) then
        (wtE (π, A, B, ε, δ) : ℚ) else 0)) =
      ∑ ℓ ∈ range (n + 1), ((4 : ℚ) ^ ℓ / ℓ.factorial) * ∑ f ∈ labs π ℓ, Gs n (sizes f) := by
    intro π
    set X := ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ ε : Fin n → Bool, ∑ δ : Fin n → Bool,
      (if Consistent (π, A, B, ε, δ) ∧ Good (π, A, B, ε, δ) then (wtE (π, A, B, ε, δ) : ℚ) else 0)
    have hav := sum_labs_div π
    rw [Fintype.card_fin] at hav
    calc X = X * ∑ ℓ ∈ range (n + 1), ((labs π ℓ).card : ℚ) / ℓ.factorial := by rw [hav, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.mul_sum]
        have : ∀ f ∈ labs π ℓ, X = 4 ^ ℓ * Gs n (sizes f) := fun f hf => per_lab (mem_labs.1 hf)
        rw [card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [this f hf]
        ring
  simp only [hπ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have H : ∀ π : Perm (Fin n), ((labs π ℓ : Finset (Fin n → Fin ℓ)) : Set (Fin n → Fin ℓ)).MapsTo sizes
      (Comp n ℓ) := fun π f hf => by
    have := sizes_mem_Comp (mem_labs.1 (mem_coe.1 hf)); rwa [Fintype.card_fin] at this
  simp only [← fun π => Finset.sum_fiberwise_of_maps_to (H π) (fun f => Gs n (sizes f))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold Nlab
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul]

/-- `choose_bridge` over the cycles: `∏ C(i,r) C(i,s) = (∏ i)^2 ∏ (1/r) C(i-1,r-1) (1/s) C(i-1,s-1)`. -/
lemma bridge_prod {ℓ : ℕ} (I r s : Fin ℓ → ℕ) (hI : ∀ j, 1 ≤ I j) (hr : ∀ j, Odd (r j)) (hs : ∀ j, Odd (s j)) :
    (∏ j, ((I j).choose (r j) : ℚ)) * ∏ j, ((I j).choose (s j) : ℚ) =
      (∏ j, (I j : ℚ)) ^ 2 * ((∏ j, (1 / (r j : ℚ)) * ((I j - 1).choose (r j - 1) : ℚ)) *
        ∏ j, (1 / (s j : ℚ)) * ((I j - 1).choose (s j - 1) : ℚ)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : 1 ≤ r j := (hr j).pos
  have h2 : 1 ≤ s j := (hs j).pos
  have hb := choose_bridge (I j) (r j) (s j) h1 h2 (hI j)
  have hb' : ((r j : ℚ) * s j) * (((I j).choose (r j) : ℚ) * (I j).choose (s j)) =
      (I j : ℚ) * I j * (((I j - 1).choose (r j - 1) : ℚ) * (I j - 1).choose (s j - 1)) := by exact_mod_cast hb
  have hr0 : (r j : ℚ) ≠ 0 := by exact_mod_cast (by omega : r j ≠ 0)
  have hs0 : (s j : ℚ) ≠ 0 := by exact_mod_cast (by omega : s j ≠ 0)
  field_simp
  linear_combination hb'

/-- **Lemma 3**, with Goupil–Schaeffer cited: `O_n = 2^{n+1} (n-1)! |F_n|`. -/
theorem lemma3 (n : ℕ) (hn : 1 ≤ n) (hGS : GSHyp n) :
    (O n : ℚ) = 2 ^ (n + 1) * (n - 1).factorial * (Fset n).card := by
  rw [O_labelled, labelled, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hGSI := hGS ℓ ℓ I I hI hI
  have hI1 : ∀ j, 1 ≤ I j := fun j => ((mem_Comp.1 hI).1 j).1
  have hcount : (Nlab n I : ℚ) * ∏ j, (I j : ℚ) = n.factorial := by
    have := count_comp hI; unfold Nlab; exact_mod_cast this
  have hG : Gs n I = (∏ j, (I j : ℚ)) ^ 2 * ∑ r ∈ oddv n ℓ, ∑ s ∈ oddv n ℓ, wAB n (∑ j, r j) (∑ j, s j) *
      ((∏ j, (1 / (r j : ℚ)) * ((I j - 1).choose (r j - 1) : ℚ)) *
        ∏ j, (1 / (s j : ℚ)) * ((I j - 1).choose (s j - 1) : ℚ)) := by
    unfold Gs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [bridge_prod I r s hI1 (mem_filter.1 hr).2 (mem_filter.1 hs).2]
    ring
  have hfac : (n.factorial : ℚ) = n * (n - 1).factorial := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.factorial_succ]
  rw [hG]
  calc (4 : ℚ) ^ ℓ / ℓ.factorial * ((Nlab n I : ℚ) * ((∏ j, (I j : ℚ)) ^ 2 * _))
      = (4 : ℚ) ^ ℓ / ℓ.factorial * (((Nlab n I : ℚ) * ∏ j, (I j : ℚ)) * ∏ j, (I j : ℚ)) *
          ∑ r ∈ oddv n ℓ, ∑ s ∈ oddv n ℓ, wAB n (∑ j, r j) (∑ j, s j) *
            ((∏ j, (1 / (r j : ℚ)) * ((I j - 1).choose (r j - 1) : ℚ)) *
              ∏ j, (1 / (s j : ℚ)) * ((I j - 1).choose (s j - 1) : ℚ)) := by ring
    _ = 2 ^ (n + 1) * (n - 1).factorial * (1 / ℓ.factorial * ((∏ j, (I j : ℚ)) * BiL n I I)) := by
      rw [hcount, hfac]
      have h4 : (4 : ℚ) ^ ℓ = 2 ^ (ℓ + ℓ) := by rw [← two_mul, pow_mul]; norm_num
      calc _ = (n - 1).factorial * (1 / ℓ.factorial * ((∏ j, (I j : ℚ)) * (2 ^ (ℓ + ℓ) * n *
            ∑ r ∈ oddv n ℓ, ∑ s ∈ oddv n ℓ, wAB n (∑ j, r j) (∑ k, s k) *
              ((∏ j, (1 / (r j : ℚ)) * ((I j - 1).choose (r j - 1) : ℚ)) *
                ∏ k, (1 / (s k : ℚ)) * ((I k - 1).choose (s k - 1) : ℚ))))) := by rw [h4]; ring
        _ = _ := by rw [← hGSI]; ring

end Commutator84
