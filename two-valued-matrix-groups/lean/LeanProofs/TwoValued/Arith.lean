import LeanProofs.TwoValued.Basic

/-!
# Arithmetic of a two-valued idempotent with values `a < 0 < b`

Put `k = 1/(b-a)` and `t = -a/(b-a)`. Then `A = kE + tJ` is a zero-one matrix. If `E` has rank `r ≥ 2`, both `k`
and `ℓ = nt` are positive integers, `rk + ℓ = tr A ≤ n`, and
`n (A²)ᵢⱼ = n k Aᵢⱼ + ℓ (Rᵢ + Cⱼ - k - ℓ)` with `R`, `C` the row and column counts of `A`.
-/

open Matrix

namespace TwoValued

variable {n : ℕ}

/-- The trace of a real idempotent matrix is its rank. -/
theorem trace_eq_rank {E : Matrix (Fin n) (Fin n) ℝ} (hE : E * E = E) : E.trace = E.rank := by
  have hp : LinearMap.IsProj (LinearMap.range E.mulVecLin) E.mulVecLin := by
    refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp [Matrix.mulVec_mulVec, hE]
  have := hp.trace
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at this
  exact this

/-- The integer data attached to a two-valued idempotent `E` of rank at least two. -/
structure Data (E : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℤ) (k l : ℤ) : Prop where
  bin : ∀ i j, A i j = 0 ∨ A i j = 1
  kpos : 1 ≤ k
  lpos : 1 ≤ l
  llt : l < n
  ent : ∀ i j, (n : ℝ) * k * E i j = n * A i j - l
  tr : ∑ i, A i i = E.rank * k + l
  sq : ∀ i j, n * ∑ m, A i m * A m j = n * k * A i j + l * (∑ m, A i m + ∑ m, A m j - k - l)

/-- The zero-one matrix marking the entries equal to `b`. -/
noncomputable def bits (b : ℝ) (E : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if E i j = b then 1 else 0

theorem bits_transpose (b : ℝ) (E : Matrix (Fin n) (Fin n) ℝ) : bits b Eᵀ = (bits b E)ᵀ := rfl

theorem bits_bin (b : ℝ) (E : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : bits b E i j = 0 ∨ bits b E i j = 1 := by
  by_cases h : E i j = b <;> simp [bits, h]

theorem bits_eq_one {b : ℝ} {E : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} : bits b E i j = 1 ↔ E i j = b := by
  by_cases h : E i j = b <;> simp [bits, h]

theorem rank_le_one_of_rows_eq {E : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i i' j, E i j = E i' j) :
    E.rank ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Matrix.rank_le_width E).trans (by omega)
  · have : E = vecMulVec (fun _ ↦ 1) (E ⟨0, hn⟩) := by
      ext i j; simp [vecMulVec_apply, h i ⟨0, hn⟩ j]
    rw [this]; exact rank_vecMulVec_le _ _

theorem rank_le_one_of_rows_const {E : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j j', E i j = E i j') :
    E.rank ≤ 1 := by
  rw [← rank_transpose]; exact rank_le_one_of_rows_eq fun i i' j ↦ h j i i'

/-- If all alternating sums over two rows and two columns vanish then the rank is at most one. -/
theorem rank_le_one_of_alt {E : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hv : ∀ i j, E i j = a ∨ E i j = b)
    (h : ∀ i i' j j', E i j + E i' j' = E i j' + E i' j) : E.rank ≤ 1 := by
  by_cases hr : ∀ i i' j, E i j = E i' j
  · exact rank_le_one_of_rows_eq hr
  · push Not at hr
    obtain ⟨i, i', j, hij⟩ := hr
    refine rank_le_one_of_rows_const fun m p q ↦ ?_
    have key : ∀ q, E i q = E i j := by
      intro q
      have h1 := h i i' j q
      rcases hv i j with e1 | e1 <;> rcases hv i' j with e2 | e2 <;> rcases hv i q with e3 | e3 <;>
        rcases hv i' q with e4 | e4 <;> rw [e1, e2] at hij <;> rw [e1, e2, e3, e4] at h1 <;> rw [e3, e1] <;>
        first | exact absurd rfl hij | linarith
    have := h m i p q
    rw [key p, key q] at this; linarith

/-- An eigenvalue of an integer matrix that is rational is an integer. -/
theorem int_of_eigen (A : Matrix (Fin n) (Fin n) ℤ) (q : ℚ) (v : Fin n → ℝ) (hv : v ≠ 0)
    (h : (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = (q : ℝ) • v) : ∃ z : ℤ, (z : ℚ) = q := by
  have hdet : (scalar (Fin n) (q : ℝ) - A.map (Int.cast : ℤ → ℝ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, h]
    ext i; simp
  have hint : IsIntegral ℤ (q : ℝ) := by
    refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
    have h2 : (A.map (Int.castRingHom ℝ)).charpoly.eval (q : ℝ) = 0 := by
      rw [Matrix.eval_charpoly]; exact hdet
    rw [Matrix.charpoly_map, Polynomial.eval_map] at h2
    exact h2
  have h3 : IsIntegral ℤ q := by
    have : IsIntegral ℤ (algebraMap ℚ ℝ q) := hint
    exact isIntegral_algebraMap_iff.1 this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  exact ⟨z, by simpa using hz⟩

theorem exists_data {E : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hE : E * E = E)
    (hv : ∀ i j, E i j = a ∨ E i j = b) (ha : a < 0) (hb : 0 < b) (hr : 2 ≤ E.rank) :
    ∃ k l : ℤ, Data E (bits b E) k l ∧ (n : ℝ) * k * a = -l ∧ (n : ℝ) * k * b = n - l := by
  classical
  have hab : 0 < b - a := by linarith
  have hn : 2 ≤ n := hr.trans (Matrix.rank_le_width E)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set A : Matrix (Fin n) (Fin n) ℤ := bits b E with hA
  have bin : ∀ i j, A i j = 0 ∨ A i j = 1 := bits_bin b E
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k * (b - a) = 1 := ⟨(b - a)⁻¹, inv_mul_cancel₀ hab.ne'⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -a * k := ⟨_, rfl⟩
  have kpos : 0 < k := by by_contra h; nlinarith
  have tpos : 0 < t := by rw [ht]; nlinarith
  have tlt : t < 1 := by nlinarith
  have ent : ∀ i j, k * E i j = A i j - t := by
    intro i j
    rcases hv i j with e | e
    · have : a ≠ b := by linarith
      simp only [hA, bits, e, this, ite_false]; push_cast; rw [ht]; ring
    · simp only [hA, bits, e, ite_true]; push_cast; rw [ht]; linarith
  have rowS : ∀ i, k * ∑ m, E i m = ∑ m, (A i m : ℝ) - n * t := by
    intro i; rw [Finset.mul_sum]; simp [ent, Finset.sum_sub_distrib]
  have colS : ∀ j, k * ∑ m, E m j = ∑ m, (A m j : ℝ) - n * t := by
    intro j; rw [Finset.mul_sum]; simp [ent, Finset.sum_sub_distrib]
  have sqr : ∀ i j, ∑ m, (A i m : ℝ) * A m j
      = k * A i j + t * (∑ m, (A i m : ℝ) + ∑ m, (A m j : ℝ) - k - n * t) := by
    intro i j
    have h1 : ∑ m, E i m * E m j = E i j := by
      have := congrFun (congrFun hE i) j; rwa [Matrix.mul_apply] at this
    have h2 : ∑ m, (A i m : ℝ) * A m j
        = k * k * ∑ m, E i m * E m j + t * (k * ∑ m, E i m) + t * (k * ∑ m, E m j) + n * t * t := by
      have : ∀ m, (A i m : ℝ) * A m j = k * k * (E i m * E m j) + t * (k * E i m) + t * (k * E m j) + t * t := by
        intro m
        have e1 : (A i m : ℝ) = k * E i m + t := by linarith [ent i m]
        have e2 : (A m j : ℝ) = k * E m j + t := by linarith [ent m j]
        rw [e1, e2]; ring
      simp only [this, Finset.sum_add_distrib, Finset.mul_sum]; simp; ring
    rw [h2, h1, rowS, colS]
    linear_combination k * ent i j
  have htr : ∑ i, (A i i : ℝ) = E.rank * k + n * t := by
    have h1 := trace_eq_rank hE
    rw [Matrix.trace] at h1; simp only [Matrix.diag_apply] at h1
    rw [← h1, Finset.sum_mul]
    have : ∀ i, (A i i : ℝ) = E i i * k + t := fun i ↦ by linarith [ent i i]
    simp [this, Finset.sum_add_distrib]
  -- `k` is rational: some alternating sum is nonzero
  have hrat : ∃ q : ℚ, (q : ℝ) = k := by
    by_contra hq
    have halt : ∀ i i' j j', E i j + E i' j' = E i j' + E i' j := by
      by_contra hne
      push Not at hne
      obtain ⟨i, i', j, j', hne⟩ := hne
      set z : ℤ := A i j + A i' j' - A i j' - A i' j with hz
      set w : ℤ := ∑ m, A i m * A m j + ∑ m, A i' m * A m j' - ∑ m, A i m * A m j' - ∑ m, A i' m * A m j with hw
      have e1 : (w : ℝ) = k * z := by
        rw [hw, hz]; push_cast
        rw [sqr, sqr, sqr, sqr]; ring
      have z0 : (z : ℝ) ≠ 0 := by
        intro h0
        apply hne
        have : k * (E i j + E i' j' - E i j' - E i' j) = z := by
          rw [hz]; push_cast; linarith [ent i j, ent i' j', ent i j', ent i' j]
        rw [h0] at this
        have := (mul_eq_zero.1 this).resolve_left kpos.ne'
        linarith
      exact hq ⟨(w : ℚ) / z, by push_cast; rw [e1]; field_simp⟩
    have := rank_le_one_of_alt hv halt
    omega
  obtain ⟨q, hq⟩ := hrat
  -- a nonzero vector of the image with coordinate sum zero is an eigenvector of `A`
  obtain ⟨v, v0, vE, vs⟩ : ∃ v : Fin n → ℝ, v ≠ 0 ∧ E *ᵥ v = v ∧ ∑ i, v i = 0 := by
    let f : LinearMap.range E.mulVecLin →ₗ[ℝ] ℝ :=
      (∑ i, LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp (Submodule.subtype _)
    have hlt : Module.finrank ℝ ℝ < Module.finrank ℝ (LinearMap.range E.mulVecLin) := by
      rw [Module.finrank_self]; exact hr
    obtain ⟨⟨v, x, hx⟩, hv1, hv2⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
    refine ⟨v, fun h ↦ hv2 (Subtype.ext h), ?_, ?_⟩
    · rw [← hx]; simp [Matrix.mulVec_mulVec, hE]
    · simpa [f] using hv1
  obtain ⟨K, hK⟩ := int_of_eigen A q v v0 (by
    ext i
    have h1 := congrFun vE i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have : ∀ j, (A i j : ℝ) * v j = k * (E i j * v j) + t * v j := fun j ↦ by
      have e1 : (A i j : ℝ) = k * E i j + t := by linarith [ent i j]
      rw [e1]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, vs, hq]; ring)
  have hKk : (K : ℝ) = k := by rw [← hq, ← hK]; simp
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (l : ℝ) = n * t := by
    refine ⟨∑ i, A i i - E.rank * K, ?_⟩
    push_cast; rw [htr, hKk]; ring
  refine ⟨K, l, ⟨bin, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hl, hKk, ht]; ring, by
    rw [hl, hKk, ht]; linear_combination (n : ℝ) * hk⟩
  · have : (0 : ℝ) < K := by rw [hKk]; exact kpos
    exact_mod_cast this
  · have : (0 : ℝ) < l := by rw [hl]; positivity
    exact_mod_cast this
  · have : (l : ℝ) < n := by rw [hl]; nlinarith
    exact_mod_cast this
  · intro i j
    rw [hl, hKk, mul_assoc, ent]; ring
  · have : ((∑ i, A i i : ℤ) : ℝ) = ((E.rank * K + l : ℤ) : ℝ) := by
      push_cast; rw [htr, hKk, hl]
    exact_mod_cast this
  · intro i j
    have : ((n * ∑ m, A i m * A m j : ℤ) : ℝ)
        = ((n * K * A i j + l * (∑ m, A i m + ∑ m, A m j - K - l) : ℤ) : ℝ) := by
      push_cast; rw [sqr, hKk, hl]; ring
    exact_mod_cast this

namespace Data

variable {E : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin n) ℤ} {k l : ℤ}

theorem npos (d : Data E A k l) : (0 : ℤ) < n := by have := d.lpos; have := d.llt; omega

theorem trace_le (d : Data E A k l) : E.rank * k + l ≤ n := by
  rw [← d.tr]
  calc ∑ i, A i i ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by rcases d.bin i i with h | h <;> omega
    _ = n := by simp

theorem transpose (d : Data E A k l) : Data Eᵀ Aᵀ k l where
  bin i j := d.bin j i
  kpos := d.kpos
  lpos := d.lpos
  llt := d.llt
  ent i j := d.ent j i
  tr := by rw [rank_transpose]; exact d.tr
  sq i j := by
    have := d.sq j i
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_congr rfl fun m _ ↦ mul_comm (A m i) (A j m), this]; ring

theorem row_nonneg (d : Data E A k l) (i : Fin n) : 0 ≤ ∑ m, A i m :=
  Finset.sum_nonneg fun m _ ↦ by rcases d.bin i m with h | h <;> omega

theorem row_le (d : Data E A k l) (i : Fin n) : ∑ m, A i m ≤ n :=
  calc ∑ m, A i m ≤ ∑ _m : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum fun m _ ↦ by rcases d.bin i m with h | h <;> omega
    _ = n := by simp

theorem row_zero (d : Data E A k l) {i : Fin n} (h : ∑ m, A i m = 0) (j : Fin n) : A i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by rcases d.bin i m with h | h <;> omega).1 h j
    (Finset.mem_univ _)

theorem row_full (d : Data E A k l) {i : Fin n} (h : ∑ m, A i m = n) (j : Fin n) : A i j = 1 := by
  have h1 : ∑ m, (1 - A i m) = 0 := by rw [Finset.sum_sub_distrib, h]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by rcases d.bin i m with h | h <;> omega).1 h1 j
    (Finset.mem_univ _)
  omega

theorem ent_inj (d : Data E A k l) {i j i' j' : Fin n} (h : A i j = A i' j') : E i j = E i' j' := by
  have h1 := d.ent i j
  have h2 := d.ent i' j'
  rw [h, ← h2] at h1
  have hn : (0 : ℝ) < n := by exact_mod_cast d.npos
  have hk : (0 : ℝ) < k := by exact_mod_cast (by linarith [d.kpos] : 0 < k)
  exact mul_left_cancel₀ (by positivity) h1

theorem rank_le_one_of_extreme (d : Data E A k l) (h : ∀ i, ∑ m, A i m = 0 ∨ ∑ m, A i m = n) :
    E.rank ≤ 1 := by
  refine rank_le_one_of_rows_const fun i j j' ↦ d.ent_inj ?_
  rcases h i with h | h
  · rw [d.row_zero h, d.row_zero h]
  · rw [d.row_full h, d.row_full h]

/-- In the coprime case the row counts are constant and strictly between `0` and `n`. -/
theorem row_const (d : Data E A k l) (hr : 2 ≤ E.rank) (hc : IsCoprime (n : ℤ) l) :
    ∃ s : ℤ, 0 < s ∧ s < n ∧ ∀ i, ∑ m, A i m = s := by
  have hn := d.npos
  have hdvd : ∀ i j, (n : ℤ) ∣ ∑ m, A i m + ∑ m, A m j - k - l := fun i j ↦
    hc.dvd_of_dvd_mul_left ⟨∑ m, A i m * A m j - k * A i j, by linear_combination -d.sq i j⟩
  let o : Fin n := ⟨0, by omega⟩
  have hcong : ∀ i i', (n : ℤ) ∣ ∑ m, A i m - ∑ m, A i' m := fun i i' ↦ by
    have := dvd_sub (hdvd i o) (hdvd i' o); ring_nf at this ⊢; exact this
  by_cases hex : ∃ i, 0 < ∑ m, A i m ∧ ∑ m, A i m < n
  · obtain ⟨i, h0, h1⟩ := hex
    refine ⟨_, h0, h1, fun i' ↦ ?_⟩
    obtain ⟨c, hc'⟩ := hcong i' i
    have h2 := d.row_nonneg i'
    have h3 := d.row_le i'
    have : c = 0 := by
      have : c < 1 := by by_contra h; nlinarith
      have : -1 < c := by by_contra h; nlinarith
      omega
    rw [this] at hc'; linarith
  · push Not at hex
    have := d.rank_le_one_of_extreme fun i ↦ by
      have h1 := d.row_nonneg i
      have h2 := d.row_le i
      have h3 := hex i
      by_cases h : 0 < ∑ m, A i m
      · exact Or.inr (le_antisymm h2 (h3 h))
      · exact Or.inl (by omega)
    omega

/-- In the coprime case `A` is the identity matrix, so `E = I - J/n`. -/
theorem coprime (d : Data E A k l) (hE : E * E = E) (hr : 2 ≤ E.rank) (hc : IsCoprime (n : ℤ) l) :
    k = 1 ∧ l = 1 ∧ A = 1 := by
  have hn := d.npos
  have hk := d.kpos
  have hl := d.lpos
  have hln := d.llt
  have htr := d.trace_le
  have hr' : (2 : ℤ) ≤ E.rank := by exact_mod_cast hr
  obtain ⟨s, s0, sn, hs⟩ := d.row_const hr hc
  obtain ⟨s', -, -, hs'⟩ := d.transpose.row_const (by rwa [rank_transpose]) hc
  simp only [Matrix.transpose_apply] at hs'
  have hss : s = s' := by
    have := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ A i j)
    simp only [hs, hs', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact mul_left_cancel₀ hn.ne' this
  subst hss
  let o : Fin n := ⟨0, by omega⟩
  have hdvd : (n : ℤ) ∣ s + s - k - l := by
    refine hc.dvd_of_dvd_mul_left ⟨∑ m, A o m * A m o - k * A o o, ?_⟩
    have := d.sq o o
    rw [hs, hs'] at this; linear_combination -this
  -- the eigenvalue on the all-ones vector is `0` or `1`
  have heig : s = l ∨ s = l + k := by
    have hrow : ∀ i, (k : ℝ) * ∑ m, E i m = s - l := by
      intro i
      have h1 : (n : ℝ) * (k * ∑ m, E i m) = n * (s - l) := by
        have : (n : ℝ) * (k * ∑ m, E i m) = ∑ m, (n : ℝ) * k * E i m := by rw [Finset.mul_sum, Finset.mul_sum]; simp [mul_assoc]
        rw [this]; simp only [d.ent, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have := hs i
        have h2 : ∑ m, (A i m : ℝ) = s := by exact_mod_cast this
        rw [h2]; simp; ring
      exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h1
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    set c : ℝ := ((s : ℝ) - l) / k with hcdef
    have hrow' : ∀ i, ∑ m, E i m = c := fun i ↦ by rw [hcdef, ← hrow i]; field_simp
    have hcc : c * c = c := by
      have h1 : ∑ m, ∑ j, E o j * E j m = ∑ m, E o m :=
        Finset.sum_congr rfl fun m _ ↦ by
          have := congrFun (congrFun hE o) m; rwa [Matrix.mul_apply] at this
      rw [Finset.sum_comm] at h1
      simp only [← Finset.mul_sum, hrow', ← Finset.sum_mul] at h1
      exact h1
    have hck : c * k = s - l := by rw [hcdef]; field_simp
    rcases mul_eq_zero.1 (by linear_combination hcc : c * (c - 1) = 0) with h | h
    · left; rw [h] at hck; have : (s : ℝ) = l := by linarith
      exact_mod_cast this
    · right; have h : c = 1 := by linarith
      rw [h] at hck; have : (s : ℝ) = l + k := by linarith
      exact_mod_cast this
  have hsl : s = l := by
    rcases heig with h | h
    · exact h
    · exfalso
      have : (n : ℤ) ∣ s := by convert hdvd using 1; omega
      exact absurd (Int.le_of_dvd s0 this) (by omega)
  have hlk : l = k := by
    subst hsl
    obtain ⟨c, hc'⟩ := hdvd
    have : c = 0 := by
      have : c < 1 := by by_contra h; nlinarith
      have : -1 < c := by by_contra h; nlinarith
      omega
    rw [this] at hc'; linarith
  subst hsl; subst hlk
  -- now `A² = kA` with all counts `k`
  have hsq : ∀ i j, ∑ m, A i m * A m j = s * A i j := by
    intro i j
    have := d.sq i j
    rw [hs, hs'] at this
    exact mul_left_cancel₀ hn.ne' (by linear_combination this)
  have habs : ∀ i j m, A i j = 1 → A i m = 1 → A m j = 1 := by
    intro i j m h1 h2
    have h3 : ∑ m, (A i m - A i m * A m j) = 0 := by
      rw [Finset.sum_sub_distrib, hsq, hs, h1]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by
      rcases d.bin i m with h | h <;> rcases d.bin m j with h' | h' <;> simp [h, h']).1 h3 m (Finset.mem_univ _)
    rw [h2] at this; linarith
  have hdiag : ∀ j, A j j = 1 := by
    intro j
    obtain ⟨i, hi⟩ : ∃ i, A i j = 1 := by
      by_contra h
      push Not at h
      have : ∑ i, A i j = 0 := Finset.sum_eq_zero fun i _ ↦ (d.bin i j).resolve_right (h i)
      rw [hs'] at this; omega
    exact habs i j j hi hi
  have htr' := d.tr
  simp only [hdiag] at htr'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htr'
  have hs1 : s = 1 := by
    have h1 : s ∣ (n : ℤ) := ⟨E.rank + 1, by linear_combination htr'⟩
    have := hc.isUnit_of_dvd' h1 (dvd_refl s)
    rcases Int.isUnit_iff.1 this with h | h <;> omega
  refine ⟨hs1, hs1, ?_⟩
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  · rw [Matrix.one_apply_ne hij]
    refine (d.bin i j).resolve_right fun h ↦ ?_
    have h1 : ∑ m ∈ ({i, j} : Finset (Fin n)), A i m ≤ ∑ m, A i m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ by
        rcases d.bin i m with h | h <;> omega
    rw [Finset.sum_pair hij, hs, hdiag, h] at h1; omega

end Data

end TwoValued
