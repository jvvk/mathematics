import LeanProofs.Prism.SingleColour

/-!
# Stanley EC1 supplement 4.7(b): colourings of the prism, columns and gap types (paper, Section 4.1-4.2)

A proper `q`-colouring of the prism is a cyclic sequence of columns `(a_i, b_i)` with `a_i ≠ b_i`, consecutive
columns differing on top and on bottom. With the gap matrix `M(c, c') = [a' ≠ a][b' ≠ b]` on the `N = q(q-1)` columns,
the colourings are the closed walks of length `n`, so their number is `trace (M^n)` (`card_colourings`).

The paper expands each gap condition into four types: `M = J - T - B + 1` (`gap_types`), where `J` (free) allows any
next column, `T` (top) keeps the bottom colour, `B` (bottom) keeps the top colour and `1` (stay) keeps the column.

**Lemma free.** A free gap forgets the past, and from a given column the signed number of next columns at a gap of
type top, bottom or stay is `λ = 3 - 2q` whatever the column: `K J = J K = λ J` for `K = 1 - T - B`. Hence
`trace (M^n) = trace (K^n) + (N + λ)^n - λ^n` (`trace_free`), and `N + λ = q^2 - 3q + 3`.
-/

namespace Prism

open Matrix Finset

/-! ### Closed walks and traces -/

section Walks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- The product along the path `i → c 0 → … → c (k-1) → j`. -/
def lin : (k : ℕ) → ι → (Fin k → ι) → ι → ℤ
  | 0, i, _, j => A i j
  | k + 1, i, c, j => A i (c 0) * lin k (c 0) (Fin.tail c) j

omit [DecidableEq ι] in
lemma sum_cons {k : ℕ} (f : (Fin (k + 1) → ι) → ℤ) :
    ∑ c, f c = ∑ x, ∑ c' : Fin k → ι, f (Fin.cons x c') := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]; rfl

lemma sum_lin : ∀ (k : ℕ) (i j : ι), ∑ c : Fin k → ι, lin A k i c j = (A ^ (k + 1)) i j
  | 0, i, j => by rw [Fintype.sum_unique, pow_one]; rfl
  | k + 1, i, j => by
    rw [sum_cons, pow_succ', mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [lin, Fin.cons_zero, Fin.tail_cons]
    rw [← Finset.mul_sum, sum_lin k x j]

omit [Fintype ι] [DecidableEq ι] in
lemma lin_eq_prod : ∀ (k : ℕ) (c : Fin (k + 1) → ι) (j : ι),
    (∏ t : Fin k, A (c t.castSucc) (c t.succ)) * A (c (Fin.last k)) j = lin A k (c 0) (Fin.tail c) j
  | 0, c, j => by simp [lin]
  | k + 1, c, j => by
    rw [Fin.prod_univ_succ, mul_assoc]
    have := lin_eq_prod k (Fin.tail c) j
    simp only [Fin.tail, Fin.succ_castSucc, Fin.succ_last] at this
    simp only [lin, Fin.tail]
    rw [← this]
    rfl

/-- **Closed walks of length `n` are counted by the trace of the `n`-th power.** -/
theorem sum_cyc_eq_trace {n : ℕ} (hn : 0 < n) :
    ∑ c : Fin n → ι, ∏ t : Fin n, A (c t) (c (nxt hn t)) = trace (A ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcyc : ∀ c : Fin (k + 1) → ι, ∏ t : Fin (k + 1), A (c t) (c (nxt hn t)) = lin A k (c 0) (Fin.tail c) (c 0) := by
    intro c
    rw [Fin.prod_univ_castSucc, ← lin_eq_prod]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      rw [nxt_of_lt hn t.castSucc (by simp)]; rfl
    · rw [nxt_last hn (Fin.last k) (by simp)]; rfl
  simp only [hcyc]
  rw [sum_cons, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.cons_zero, Fin.tail_cons, Matrix.diag]
  exact sum_lin A k i i

end Walks

/-! ### Columns, colourings and gap types -/

variable (q : ℕ)

/-- A column: a top colour and a different bottom colour. -/
abbrev Column := {p : Fin q × Fin q // p.1 ≠ p.2}

/-- The gap matrix: the next column differs on top and on bottom. -/
def gapM : Matrix (Column q) (Column q) ℤ := fun c c' => if c'.1.1 ≠ c.1.1 ∧ c'.1.2 ≠ c.1.2 then 1 else 0

/-- Free gap: any next column. -/
def Jt : Matrix (Column q) (Column q) ℤ := fun _ _ => 1

/-- Top gap: the bottom colour is kept. -/
def Tt : Matrix (Column q) (Column q) ℤ := fun c c' => if c'.1.2 = c.1.2 then 1 else 0

/-- Bottom gap: the top colour is kept. -/
def Bt : Matrix (Column q) (Column q) ℤ := fun c c' => if c'.1.1 = c.1.1 then 1 else 0

/-- **The four gap types**: `[a' ≠ a][b' ≠ b] = 1 - [b' = b] - [a' = a] + [c' = c]`. -/
lemma gap_types : gapM q = Jt q - Tt q - Bt q + 1 := by
  ext c c'
  simp only [gapM, Jt, Tt, Bt, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply]
  have e : c = c' ↔ c'.1.1 = c.1.1 ∧ c'.1.2 = c.1.2 := by
    rw [Subtype.ext_iff, Prod.ext_iff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  by_cases h1 : c'.1.1 = c.1.1 <;> by_cases h2 : c'.1.2 = c.1.2 <;> simp [h1, h2, e]

variable {q}

/-- The proper colourings of the prism with `q` colours. -/
def colourings {n : ℕ} (hn : 0 < n) (q : ℕ) : Finset ((Fin n → Fin q) × (Fin n → Fin q)) :=
  univ.filter fun p => ∀ i, p.1 i ≠ p.2 i ∧ p.1 (nxt hn i) ≠ p.1 i ∧ p.2 (nxt hn i) ≠ p.2 i

/-- **Colourings are closed walks of columns.** -/
theorem card_colourings {n : ℕ} (hn : 0 < n) : ((colourings hn q).card : ℤ) = trace (gapM q ^ n) := by
  rw [← sum_cyc_eq_trace _ hn]
  have hterm : ∀ c : Fin n → Column q, ∏ t, gapM q (c t) (c (nxt hn t)) =
      if ∀ t, (c (nxt hn t)).1.1 ≠ (c t).1.1 ∧ (c (nxt hn t)).1.2 ≠ (c t).1.2 then 1 else 0 := by
    intro c; simp only [gapM]; rw [Finset.prod_boole]; simp
  simp only [hterm, Finset.sum_boole]
  congr 1
  refine (Finset.card_bij (fun c _ => (fun t => (c t).1.1, fun t => (c t).1.2)) ?_ ?_ ?_).symm
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [colourings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i => ⟨(c i).2, (hc i).1, (hc i).2⟩
  · intro c _ c' _ h
    simp only [Prod.mk.injEq] at h
    funext t; apply Subtype.ext; exact Prod.ext (congrFun h.1 t) (congrFun h.2 t)
  · intro p hp
    simp only [colourings, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨fun t => ⟨(p.1 t, p.2 t), (hp t).1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun t => ⟨(hp t).2.1, (hp t).2.2⟩

/-! ### Lemma free -/

lemma card_column : Fintype.card (Column q) = q * (q - 1) := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun p : Fin q × Fin q => p.1 ≠ p.2) = (univ : Finset (Fin q)).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]

/-- The columns with a given bottom colour: `q - 1`. -/
lemma card_bottom (b : Fin q) : (univ.filter fun c : Column q => c.1.2 = b).card = q - 1 := by
  have hinj : Set.InjOn (fun c : Column q => c.1.1) (univ.filter fun c : Column q => c.1.2 = b) := by
    intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    exact Subtype.ext (Prod.ext h (hc.trans hc'.symm))
  rw [← Finset.card_image_of_injOn hinj]
  have : ((univ.filter fun c : Column q => c.1.2 = b).image fun c => c.1.1) = univ.erase b := by
    ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨c, hc, rfl⟩; rw [← hc]; exact ⟨c.2, trivial⟩
    · intro h; exact ⟨⟨(a, b), h.1⟩, rfl, rfl⟩
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The columns with a given top colour: `q - 1`. -/
lemma card_top (a : Fin q) : (univ.filter fun c : Column q => c.1.1 = a).card = q - 1 := by
  have hinj : Set.InjOn (fun c : Column q => c.1.2) (univ.filter fun c : Column q => c.1.1 = a) := by
    intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    exact Subtype.ext (Prod.ext (hc.trans hc'.symm) h)
  rw [← Finset.card_image_of_injOn hinj]
  have : ((univ.filter fun c : Column q => c.1.1 = a).image fun c => c.1.2) = univ.erase a := by
    ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨c, hc, rfl⟩; rw [← hc]; exact ⟨fun h => c.2 h.symm, trivial⟩
    · intro h; exact ⟨⟨(a, b), fun e => h.1 e.symm⟩, rfl, rfl⟩
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- `K = 1 - T - B`: the gap types other than free, with their signs. -/
def Kt : Matrix (Column q) (Column q) ℤ := 1 - Tt q - Bt q

/-- The signed number of next columns at a non-free gap: `λ = 3 - 2q`, whatever the column. -/
lemma Kt_row (c : Column q) : ∑ c', Kt c c' = 3 - 2 * (q : ℤ) := by
  have hT : ∑ c', Tt q c c' = (q : ℤ) - 1 := by
    simp only [Tt]; rw [Finset.sum_boole, card_bottom]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact absurd c.1.1.isLt (by omega)
    · push_cast [Nat.cast_sub hq]; ring
  have hB : ∑ c', Bt q c c' = (q : ℤ) - 1 := by
    simp only [Bt]; rw [Finset.sum_boole, card_top]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact absurd c.1.1.isLt (by omega)
    · push_cast [Nat.cast_sub hq]; ring
  simp only [Kt, Matrix.sub_apply, Finset.sum_sub_distrib, hT, hB, Matrix.one_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

lemma Kt_col (c' : Column q) : ∑ c, Kt c c' = 3 - 2 * (q : ℤ) := by
  have hT : ∑ c, Tt q c c' = (q : ℤ) - 1 := by
    simp only [Tt, eq_comm (a := c'.1.2)]; rw [Finset.sum_boole, card_bottom]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact absurd c'.1.1.isLt (by omega)
    · push_cast [Nat.cast_sub hq]; ring
  have hB : ∑ c, Bt q c c' = (q : ℤ) - 1 := by
    simp only [Bt, eq_comm (a := c'.1.1)]; rw [Finset.sum_boole, card_top]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact absurd c'.1.1.isLt (by omega)
    · push_cast [Nat.cast_sub hq]; ring
  simp only [Kt, Matrix.sub_apply, Finset.sum_sub_distrib, hT, hB, Matrix.one_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

variable (q)

lemma KJ : Kt (q := q) * Jt q = (3 - 2 * (q : ℤ)) • Jt q := by
  ext c c''; simp only [Matrix.mul_apply, Jt, mul_one, Kt_row, Matrix.smul_apply, smul_eq_mul]

lemma JK : Jt q * Kt (q := q) = (3 - 2 * (q : ℤ)) • Jt q := by
  ext c c''; simp only [Matrix.mul_apply, Jt, one_mul, Kt_col, Matrix.smul_apply, smul_eq_mul]; ring

lemma JJ : Jt q * Jt q = (Fintype.card (Column q) : ℤ) • Jt q := by
  ext c c''; simp [Matrix.mul_apply, Jt]

/-- The free-gap recursion: `(J + K)^n = K^n + s_n J`. -/
def sfree (N lam : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => lam ^ n + (N + lam) * sfree N lam n

lemma sfree_mul (N lam : ℤ) : ∀ n, sfree N lam n * N = (N + lam) ^ n - lam ^ n
  | 0 => by simp [sfree]
  | n + 1 => by
    simp only [sfree]; rw [add_mul, mul_assoc, sfree_mul N lam n]; ring

lemma pow_free (n : ℕ) : (Jt q + Kt (q := q)) ^ n =
    Kt (q := q) ^ n + sfree (Fintype.card (Column q)) (3 - 2 * (q : ℤ)) n • Jt q := by
  have hKJ : ∀ m, Kt (q := q) ^ m * Jt q = (3 - 2 * (q : ℤ)) ^ m • Jt q := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, KJ, smul_smul, pow_succ]
  induction n with
  | zero => simp [sfree]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, hKJ, ← pow_succ, Matrix.smul_mul, Matrix.smul_mul, JJ, JK,
      smul_smul, smul_smul, sfree]
    rw [mul_comm (_ + _) (sfree _ _ n), mul_add]
    simp only [add_smul]
    abel

/-- **Lemma free.** The type words with at least one free gap contribute `(q^2 - 3q + 3)^n - (3 - 2q)^n`. -/
theorem trace_free (n : ℕ) :
    trace (gapM q ^ n) = trace (Kt (q := q) ^ n) + (((q : ℤ) ^ 2 - 3 * q + 3) ^ n - (3 - 2 * (q : ℤ)) ^ n) := by
  have hM : gapM q = Jt q + Kt (q := q) := by rw [gap_types, Kt]; abel
  have htJ : trace (Jt q) = (Fintype.card (Column q) : ℤ) := by simp [trace, Jt]
  rw [hM, pow_free, trace_add, trace_smul, htJ, smul_eq_mul, sfree_mul, card_column]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · push_cast [Nat.cast_sub hq]; ring_nf

end Prism
