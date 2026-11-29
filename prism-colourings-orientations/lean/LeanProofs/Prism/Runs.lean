import LeanProofs.Prism.Colour

/-!
# Stanley EC1 supplement 4.7(b): type words with no free gap (paper, Lemmas runs and sumruns)

With no free gap only the cyclic word `w` in `t` (top) and `b` (bottom) matters; `f(w) = trace (P w)` for the ordered
product `P w` of the matrices `T`, `B`.

* `Tt_sq`, `Bt_sq`: `T^2 = (q-1) T` and `B^2 = (q-1) B`. Within a run of `t`'s only the last top colour matters;
  each earlier choice is free, `q - 1` ways.
* `trace_TB_pow`: `trace ((TB)^s) = (q-1)^(2s) + (q-1) = χ_{C_{2s}}(q)`. `TB` factors through the colours, and the
  final colours of the runs, read round the circle, are a closed walk in the complete graph `K_q`, that is, a proper
  colouring of the cycle `C_{2s}`; their number is `trace ((J - I)^(2s))`.
-/

namespace Prism

open Matrix Finset

variable {q : ℕ}

lemma cast_pred (hq : 1 ≤ q) : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [Nat.cast_sub hq]; ring

variable (q)

/-- **Within a run only the last choice matters**: `T^2 = (q-1) T`. -/
lemma Tt_sq : Tt q * Tt q = ((q : ℤ) - 1) • Tt q := by
  ext c c''
  have hq : 1 ≤ q := by have := c.1.1.isLt; omega
  simp only [Matrix.mul_apply, Tt, Matrix.smul_apply, smul_eq_mul]
  have : ∀ c' : Column q, ((if c'.1.2 = c.1.2 then (1 : ℤ) else 0) * if c''.1.2 = c'.1.2 then 1 else 0) =
      if c'.1.2 = c.1.2 then (if c''.1.2 = c.1.2 then 1 else 0) else 0 := by
    intro c'; by_cases h : c'.1.2 = c.1.2 <;> simp [h]
  simp only [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_bottom, nsmul_eq_mul, cast_pred hq]

lemma Bt_sq : Bt q * Bt q = ((q : ℤ) - 1) • Bt q := by
  ext c c''
  have hq : 1 ≤ q := by have := c.1.1.isLt; omega
  simp only [Matrix.mul_apply, Bt, Matrix.smul_apply, smul_eq_mul]
  have : ∀ c' : Column q, ((if c'.1.1 = c.1.1 then (1 : ℤ) else 0) * if c''.1.1 = c'.1.1 then 1 else 0) =
      if c'.1.1 = c.1.1 then (if c''.1.1 = c.1.1 then 1 else 0) else 0 := by
    intro c'; by_cases h : c'.1.1 = c.1.1 <;> simp [h]
  simp only [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_top, nsmul_eq_mul, cast_pred hq]

lemma trace_Tt : trace (Tt q) = (q : ℤ) * (q - 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [trace]
  · simp only [trace, Matrix.diag, Tt, ite_true, Finset.sum_const, Finset.card_univ, card_column,
      nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub hq]; ring

lemma trace_Bt : trace (Bt q) = (q : ℤ) * (q - 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [trace]
  · simp only [trace, Matrix.diag, Bt, ite_true, Finset.sum_const, Finset.card_univ, card_column,
      nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub hq]; ring

/-! ### The cycle `C_r`: closed walks in `K_q` -/

/-- The adjacency matrix of the complete graph on the colours. -/
def Kq : Matrix (Fin q) (Fin q) ℤ := fun x y => if x = y then 0 else 1

/-- The all-ones matrix on the colours. -/
def Jq : Matrix (Fin q) (Fin q) ℤ := fun _ _ => 1

/-- `(J - I)^r = (-1)^r I + c_r J`. -/
def cK (q : ℕ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => (-1) ^ r + ((q : ℤ) - 1) * cK q r

lemma cK_mul : ∀ r, cK q r * q = ((q : ℤ) - 1) ^ r - (-1) ^ r
  | 0 => by simp [cK]
  | r + 1 => by simp only [cK]; rw [add_mul, mul_assoc, cK_mul r]; ring

lemma Kq_eq : Kq q = Jq q - 1 := by
  ext x y; simp only [Kq, Jq, Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> simp

lemma JqKq : Jq q * Kq q = ((q : ℤ) - 1) • Jq q := by
  ext x y
  simp only [Matrix.mul_apply, Jq, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one, Kq]
  have e : ∀ z : Fin q, (if z = y then (0 : ℤ) else 1) = 1 - if z = y then 1 else 0 := fun z => by
    split_ifs <;> simp
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma Kq_pow : ∀ r, Kq q ^ r = (-1 : ℤ) ^ r • (1 : Matrix (Fin q) (Fin q) ℤ) + cK q r • Jq q
  | 0 => by ext x y; simp [cK]
  | r + 1 => by
    rw [pow_succ, Kq_pow r, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, JqKq, Kq_eq,
      smul_sub, smul_smul, cK, pow_succ]
    module

/-- **Proper colourings of the cycle `C_r`** (closed walks of length `r` in `K_q`): `(q-1)^r + (-1)^r (q-1)`. -/
lemma trace_Kq_pow (r : ℕ) : trace (Kq q ^ r) = ((q : ℤ) - 1) ^ r + (-1) ^ r * ((q : ℤ) - 1) := by
  rw [Kq_pow, trace_add, trace_smul, trace_smul, trace_one]
  have : trace (Jq q) = q := by simp [trace, Jq]
  rw [this, Fintype.card_fin, smul_eq_mul, smul_eq_mul, cK_mul]; ring

/-- `T B` factors through the colours: `E` records "a colour other than the bottom", `F` "the top colour". -/
def Em : Matrix (Column q) (Fin q) ℤ := fun c x => if x ≠ c.1.2 then 1 else 0
def Fm : Matrix (Fin q) (Column q) ℤ := fun x c => if c.1.1 = x then 1 else 0

lemma TB_eq : Tt q * Bt q = Em q * Fm q := by
  ext c c''
  simp only [Matrix.mul_apply, Tt, Bt, Em, Fm]
  -- both sides are `[a'' ≠ b]`
  have lhs : ∑ c' : Column q, (if c'.1.2 = c.1.2 then (1 : ℤ) else 0) * (if c''.1.1 = c'.1.1 then 1 else 0) =
      if c''.1.1 ≠ c.1.2 then 1 else 0 := by
    by_cases h : c''.1.1 = c.1.2
    · rw [if_neg (not_not.2 h)]
      refine Finset.sum_eq_zero fun c' _ => ?_
      by_cases h1 : c'.1.2 = c.1.2
      · have : c''.1.1 ≠ c'.1.1 := fun e => c'.2 (e.symm.trans (h.trans h1.symm))
        simp [this]
      · simp [h1]
    · rw [if_pos h, Finset.sum_eq_single ⟨(c''.1.1, c.1.2), h⟩]
      · simp
      · intro c' _ hc'
        by_cases h1 : c'.1.2 = c.1.2
        · have : c''.1.1 ≠ c'.1.1 := fun e => hc' (Subtype.ext (Prod.ext e.symm h1))
          simp [this]
        · simp [h1]
      · simp
  have rhs : ∑ x : Fin q, (if x ≠ c.1.2 then (1 : ℤ) else 0) * (if c''.1.1 = x then 1 else 0) =
      if c''.1.1 ≠ c.1.2 then 1 else 0 := by
    rw [Finset.sum_eq_single c''.1.1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]; simp
  rw [lhs, rhs]

lemma FE_eq : Fm q * Em q = Kq q * Kq q := by
  ext x y
  simp only [Matrix.mul_apply, Fm, Em, Kq]
  have hsub : (∑ c : Column q, (if c.1.1 = x then (1 : ℤ) else 0) * (if y ≠ c.1.2 then 1 else 0)) =
      ∑ p : Fin q × Fin q, if p.1 ≠ p.2 then (if p.1 = x then (1 : ℤ) else 0) * (if y ≠ p.2 then 1 else 0) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun p => by simp) (fun p : Fin q × Fin q =>
      (if p.1 = x then (1 : ℤ) else 0) * (if y ≠ p.2 then 1 else 0))).symm
  rw [hsub, Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : x = b <;> by_cases h2 : b = y
  · subst h1; subst h2; simp
  · subst h1; simp
  · subst h2; simp [h1]
  · simp [h1, h2, Ne.symm h2]

lemma EF_pow : ∀ s : ℕ, (Em q * Fm q) ^ (s + 1) = Em q * (Fm q * Em q) ^ s * Fm q
  | 0 => by simp
  | s + 1 => by
    rw [pow_succ, EF_pow s, pow_succ]
    simp only [Matrix.mul_assoc]

/-- **Lemma runs, the alternating words**: `trace ((TB)^s) = χ_{C_{2s}}(q)`. -/
lemma trace_TB_pow (s : ℕ) (hs : 0 < s) :
    trace ((Tt q * Bt q) ^ s) = ((q : ℤ) - 1) ^ (2 * s) + ((q : ℤ) - 1) := by
  obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [TB_eq, EF_pow, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ, FE_eq, ← sq,
    ← pow_mul, trace_Kq_pow]
  rw [Even.neg_one_pow ⟨s + 1, by ring⟩, one_mul]

lemma trace_BT_pow (s : ℕ) (hs : 0 < s) :
    trace ((Bt q * Tt q) ^ s) = ((q : ℤ) - 1) ^ (2 * s) + ((q : ℤ) - 1) := by
  obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have : (Bt q * Tt q) ^ (s + 1) = Bt q * (Tt q * Bt q) ^ s * Tt q := by
    clear hs
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]
  exact trace_TB_pow q (s + 1) (by omega)

end Prism
