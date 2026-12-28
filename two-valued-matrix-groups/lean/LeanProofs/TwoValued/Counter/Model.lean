import LeanProofs.TwoValued.Counter.Degree

/-!
# The group of the counterexample

`R` is a set of 96 vectors on `X = 𝔽₂⁴`: four times the signed point masses, the signed characters, and the characters times
the sign of the quadratic form `Q`. `K` is the group of all real matrices permuting `R` (acting on rows, from the right). It
contains the signed translations and modulations `hM`, a Fourier matrix `cM` of order three and the plane rotations `sM`, so it
satisfies `Config` with `z = -1`.
-/

open Matrix

namespace TwoValued.Counter

/-- The quadratic form. -/
def Q (x : X) : ZMod 2 := x.1 * x.2.1 + x.2.2.1 * x.2.2.2

/-- The sign `(-1)^e`. -/
def sg (e : ZMod 2) : ℤ := if e = 0 then 1 else -1

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by revert a b; decide
theorem sg_zero : sg 0 = 1 := rfl
theorem sg_sq (a : ZMod 2) : sg a * sg a = 1 := by revert a; decide
theorem sg_cases (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by revert a; decide

theorem Q_add (x y : X) : Q (x + y) = Q x + Q y + br x y := by simp only [Q, br, Prod.fst_add, Prod.snd_add]; ring

theorem eq_add_iff (x y u : X) : y = x + u ↔ x = y + u := by
  constructor <;> rintro rfl <;> rw [add_assoc, add_self, add_zero]

theorem rot_add (p q x y : X) : rot p q (x + y) = rot p q x + rot p q y := by
  simp only [rot, br_add_left, add_smul]; abel

theorem rot3 : ∀ p q, br p q = 1 → ∀ y, rot p q (rot p q (rot p q y)) = y := by decide +kernel

theorem br_rot : ∀ p q, br p q = 1 → ∀ x y, br (rot p q x) (rot p q y) = br x y := by
  intro p q hpq x y
  have h1 : br q p = 1 := by rw [br_comm]; exact hpq
  simp only [rot, br_add_right, br_add_left, br_smul_left, br_smul_right, br_self, hpq, h1, br_comm p y, br_comm q y]
  generalize br x p = a; generalize br x q = b; generalize br y p = c; generalize br y q = d; generalize br x y = e
  revert a b c d e; decide

/-- The rotation changes `Q` by a linear form. -/
theorem Q_rot : ∀ p q, br p q = 1 → ∀ y, Q (rot p q y) = Q y + br ((Q (p + q) + 1) • q + (Q p + 1) • p) y := by
  decide +kernel

/-! ### The matrices -/

/-- Signed translation and modulation. -/
noncomputable def hM (w : X × X) : Matrix X X ℝ := fun x y ↦ if y = x + w.1 then (sg (br w.2 x) : ℝ) else 0

/-- The Fourier matrix of order three. -/
noncomputable def cM : Matrix X X ℝ := fun x y ↦ (sg (br x y + Q y) : ℝ) / 4

/-- Rotation of the plane `⟨p, q⟩`. -/
noncomputable def sM (p q : X) : Matrix X X ℝ := fun x y ↦ if x = rot p q y then 1 else 0

theorem vecMul_hM (r : X → ℝ) (w : X × X) (y : X) : (r ᵥ* hM w) y = r (y + w.1) * sg (br w.2 (y + w.1)) := by
  simp only [Matrix.vecMul, dotProduct, hM, eq_add_iff _ y, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem vecMul_sM (r : X → ℝ) (p q y : X) : (r ᵥ* sM p q) y = r (rot p q y) := by
  simp only [Matrix.vecMul, dotProduct, sM, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mul_eq (A M : Matrix X X ℝ) (x y : X) : (A * M) x y = (A x ᵥ* M) y := rfl

theorem hM_mul (w t : X × X) : hM w * hM t = (sg (br t.2 w.1) : ℝ) • hM (w + t) := by
  ext x y
  rw [mul_eq, vecMul_hM, Matrix.smul_apply, hM, hM]
  have e : y + t.1 = x + w.1 ↔ y = x + (w + t).1 := by
    rw [Prod.fst_add, ← add_assoc, eq_add_iff (x + w.1), eq_comm]
  by_cases h : y = x + (w + t).1
  · rw [ite_eq_left h, ite_eq_left (e.2 h), e.2 h, smul_eq_mul]
    have : sg (br w.2 x) * sg (br t.2 (x + w.1)) = sg (br t.2 w.1) * sg (br (w + t).2 x) := by
      rw [br_add_right, Prod.snd_add, br_add_left, sg_add, sg_add]; ring
    exact_mod_cast this
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (e.1 h')), zero_mul, smul_zero]

theorem sum_char : ∀ t : X, ∑ x, sg (br t x) = if t = 0 then 16 else 0 := by decide +kernel
theorem sum_quad : ∀ t : X, ∑ x, sg (Q x + br t x) = 4 * sg (Q t) := by decide +kernel

theorem cM_hM (u v : X) : cM * hM (u, v) = (sg (Q u + br v u) : ℝ) • (hM (u + v, u) * cM) := by
  ext x y
  have h1 : (hM (u + v, u) * cM) x y = sg (br u x) * cM (x + (u + v)) y := by
    simp only [Matrix.mul_apply, hM, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_eq, vecMul_hM, Matrix.smul_apply, h1, smul_eq_mul]
  have : sg (br x (y + u) + Q (y + u)) * sg (br v (y + u)) =
      sg (Q u + br v u) * (sg (br u x) * sg (br (x + (u + v)) y + Q y)) := by
    simp only [← sg_add]
    congr 1
    simp only [Q_add, br_add_right, br_add_left, br_comm y u, br_comm x u]
    ring_nf
  have := congrArg (fun k : ℤ ↦ (k : ℝ) / 4) this
  simp only [cM]
  push_cast at this
  linear_combination this

theorem sM_hM {p q : X} (hpq : br p q = 1) (u v : X) : sM p q * hM (u, v) = hM (rot p q u, rot p q v) * sM p q := by
  ext x y
  rw [mul_eq, vecMul_hM, mul_eq, vecMul_sM]
  simp only [sM, hM]
  have e : x = rot p q (y + u) ↔ rot p q y = x + rot p q u := by rw [rot_add, eq_add_iff]
  by_cases h : x = rot p q (y + u)
  · rw [ite_eq_left h, ite_eq_left (e.1 h), h, br_rot p q hpq, one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (e.2 h')), zero_mul]

/-! ### The 96 vectors -/

/-- The vectors, over the integers: kind, label, sign. -/
def rv (k : Fin 3 × X × ZMod 2) (x : X) : ℤ :=
  sg k.2.2 * if k.1 = 0 then (if x = k.2.1 then 4 else 0) else if k.1 = 1 then sg (br k.2.1 x) else sg (Q x + br k.2.1 x)

theorem rv0 (z x : X) (e : ZMod 2) : rv (0, z, e) x = sg e * if x = z then 4 else 0 := rfl
theorem rv1 (z x : X) (e : ZMod 2) : rv (1, z, e) x = sg e * sg (br z x) := rfl
theorem rv2 (z x : X) (e : ZMod 2) : rv (2, z, e) x = sg e * sg (Q x + br z x) := rfl

theorem kinds (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

/-- The set of the 96 vectors. -/
def R : Set (X → ℝ) := Set.range fun k x ↦ (rv k x : ℝ)

/-- `M` maps `R` into itself. -/
def Pres (M : Matrix X X ℝ) : Prop := ∀ r ∈ R, r ᵥ* M ∈ R

theorem Pres.mul {M N : Matrix X X ℝ} (hM : Pres M) (hN : Pres N) : Pres (M * N) := fun r hr ↦ by
  rw [← Matrix.vecMul_vecMul]; exact hN _ (hM r hr)

theorem pres_one : Pres 1 := fun r hr ↦ by rwa [Matrix.vecMul_one]

theorem pres_neg_one : Pres (-1) := by
  rintro _ ⟨⟨k, z, e⟩, rfl⟩
  refine ⟨(k, z, e + 1), ?_⟩
  ext x
  rw [Matrix.vecMul_neg, Matrix.vecMul_one, Pi.neg_apply]
  simp only [rv, sg_add]
  have : sg 1 = -1 := rfl
  rw [this]; push_cast; ring

theorem pres_hM (w : X × X) : Pres (hM w) := by
  obtain ⟨u, v⟩ := w
  rintro _ ⟨⟨k, z, e⟩, rfl⟩
  have key : ∃ k', ∀ y, rv k' y = rv (k, z, e) (y + u) * sg (br v (y + u)) := by
    rcases kinds k with rfl | rfl | rfl
    · refine ⟨(0, z + u, e + br v z), fun y ↦ ?_⟩
      simp only [rv0]
      by_cases h : y = z + u
      · have h' : y + u = z := ((eq_add_iff _ _ _).1 h).symm
        rw [ite_eq_left h, h', ite_eq_left rfl, sg_add]; ring
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((eq_add_iff _ _ _).2 h'.symm)]; ring
    · refine ⟨(1, z + v, e + br (z + v) u), fun y ↦ ?_⟩
      simp only [rv1, br_add_left, br_add_right, sg_add]; ring
    · refine ⟨(2, z + v + u, e + (Q u + br (z + v) u)), fun y ↦ ?_⟩
      simp only [rv2, br_add_left, br_add_right, sg_add, Q_add, br_comm y u]; ring
  obtain ⟨k', hk⟩ := key
  refine ⟨k', ?_⟩
  ext y
  rw [vecMul_hM]
  change (rv k' y : ℝ) = (rv (k, z, e) (y + u) : ℝ) * (sg (br v (y + u)) : ℝ)
  exact_mod_cast hk y

theorem pres_sM {p q : X} (hpq : br p q = 1) : Pres (sM p q) := by
  rintro _ ⟨⟨k, z, e⟩, rfl⟩
  have hb : ∀ y, br z (rot p q y) = br (rot p q (rot p q z)) y := fun y ↦ by
    rw [← br_rot p q hpq _ y, rot3 p q hpq]
  have key : ∃ k', ∀ y, rv k' y = rv (k, z, e) (rot p q y) := by
    rcases kinds k with rfl | rfl | rfl
    · refine ⟨(0, rot p q (rot p q z), e), fun y ↦ ?_⟩
      have : y = rot p q (rot p q z) ↔ rot p q y = z := by
        constructor
        · rintro rfl; exact rot3 p q hpq z
        · rintro rfl; exact (rot3 p q hpq y).symm
      simp only [rv0, this]
    · refine ⟨(1, rot p q (rot p q z), e), fun y ↦ ?_⟩
      simp only [rv1, hb]
    · refine ⟨(2, (Q (p + q) + 1) • q + (Q p + 1) • p + rot p q (rot p q z), e), fun y ↦ ?_⟩
      simp only [rv2, hb, Q_rot p q hpq y, br_add_left, add_assoc]
  obtain ⟨k', hk⟩ := key
  refine ⟨k', ?_⟩
  ext y
  rw [vecMul_sM]
  change (rv k' y : ℝ) = (rv (k, z, e) (rot p q y) : ℝ)
  exact_mod_cast hk y

theorem pres_cM : Pres cM := by
  rintro _ ⟨⟨k, z, e⟩, rfl⟩
  have key : ∃ k', ∀ y, 4 * rv k' y = ∑ x, rv (k, z, e) x * sg (br x y + Q y) := by
    rcases kinds k with rfl | rfl | rfl
    · refine ⟨(2, z, e), fun y ↦ ?_⟩
      simp only [rv0, rv2, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sg_add]; ring
    · refine ⟨(0, z, e + Q z), fun y ↦ ?_⟩
      have h1 : ∀ x, rv (1, z, e) x * sg (br x y + Q y) = sg e * sg (Q y) * sg (br (z + y) x) := fun x ↦ by
        simp only [rv1, sg_add, br_add_left, br_comm x y]; ring
      have h2 : z + y = 0 ↔ y = z := by
        constructor
        · intro h; rw [← zero_add y, ← add_self z, add_assoc, h, add_zero]
        · rintro rfl; exact add_self _
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.mul_sum, sum_char]
      simp only [rv0, h2, sg_add]
      by_cases h : y = z
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    · refine ⟨(1, z, e + Q z), fun y ↦ ?_⟩
      have h1 : ∀ x, rv (2, z, e) x * sg (br x y + Q y) = sg e * sg (Q y) * sg (Q x + br (z + y) x) := fun x ↦ by
        simp only [rv2, sg_add, br_add_left, br_comm x y]; ring
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.mul_sum, sum_quad, Q_add]
      simp only [rv1, sg_add]
      have := sg_sq (Q y)
      linear_combination (-4 * sg e * sg (Q z) * sg (br z y)) * this
  obtain ⟨k', hk⟩ := key
  refine ⟨k', ?_⟩
  ext y
  have := congrArg (fun k : ℤ ↦ (k : ℝ) / 4) (hk y)
  push_cast at this
  simp only [Matrix.vecMul, dotProduct, cM]
  rw [show ((rv k' y : ℤ) : ℝ) = 4 * (rv k' y : ℝ) / 4 by ring, this, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-! ### The group -/

/-- All invertible real matrices permuting `R`. -/
def K : Subgroup (Matrix X X ℝ)ˣ where
  carrier := {M | Pres M.val ∧ Pres (M⁻¹).val}
  mul_mem' := fun hM hN ↦ ⟨hM.1.mul hN.1, by rw [_root_.mul_inv_rev]; exact hN.2.mul hM.2⟩
  one_mem' := ⟨pres_one, by rw [inv_one]; exact pres_one⟩
  inv_mem' := fun hM ↦ ⟨hM.2, by rw [inv_inv]; exact hM.1⟩

theorem hM_zero : hM 0 = 1 := by
  ext x y
  simp [hM, Matrix.one_apply, br_zero, sg_zero, eq_comm]

theorem hM_inv (w : X × X) : hM w * ((sg (br w.2 w.1) : ℝ) • hM w) = 1 := by
  rw [Matrix.mul_smul, hM_mul, add_self', hM_zero, smul_smul]
  have : ((sg (br w.2 w.1) : ℤ) : ℝ) * (sg (br w.2 w.1) : ℤ) = 1 := by exact_mod_cast sg_sq _
  rw [this, one_smul]

theorem pres_sg (e : ZMod 2) {M : Matrix X X ℝ} (h : Pres M) : Pres ((sg e : ℝ) • M) := by
  rcases sg_cases e with h' | h' <;> rw [h']
  · simpa using h
  · have := pres_neg_one.mul h
    simpa using this

/-- `-1`. -/
noncomputable def zK : K := ⟨-1, by simpa using pres_neg_one, by simpa using pres_neg_one⟩

/-- The signed translations and modulations. -/
noncomputable def hK (w : X × X) : K :=
  ⟨⟨hM w, (sg (br w.2 w.1) : ℝ) • hM w, hM_inv w, by rw [Matrix.smul_mul, ← Matrix.mul_smul]; exact hM_inv w⟩,
    pres_hM w, pres_sg _ (pres_hM w)⟩

theorem cM3 : cM * cM * cM = 1 := by
  have key : ∀ x y : X, ∑ t, (∑ r, sg (br x r + Q r) * sg (br r t + Q t)) * sg (br t y + Q y) = if x = y then 64 else 0 := by
    decide +kernel
  ext x y
  have := congrArg (fun k : ℤ ↦ (k : ℝ) / 64) (key x y)
  simp only [Matrix.mul_apply, cM, Matrix.one_apply]
  push_cast at this
  rw [Finset.sum_div] at this
  rw [show (if x = y then (1 : ℝ) else 0) = (if x = y then 64 else 0) / 64 by split_ifs <;> norm_num, ← this]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

theorem sM3 {p q : X} (hpq : br p q = 1) : sM p q * sM p q * sM p q = 1 := by
  ext x y
  rw [mul_eq, vecMul_sM, mul_eq, vecMul_sM]
  simp only [sM, rot3 p q hpq, Matrix.one_apply]

/-- A matrix of order three permuting `R`, as an element of `K`. -/
noncomputable def ofCube (M : Matrix X X ℝ) (h : M * M * M = 1) (hM : Pres M) : K :=
  ⟨⟨M, M * M, by rw [← mul_assoc]; exact h, h⟩, hM, hM.mul hM⟩

/-- The Fourier matrix in `K`. -/
noncomputable def cK : K := ofCube cM cM3 pres_cM

/-- The rotations in `K`. -/
noncomputable def sK (p q : X) : K := if h : br p q = 1 then ofCube (sM p q) (sM3 h) (pres_sM h) else 1

theorem ext' {g k : K} (h : g.1.val = k.1.val) : g = k := Subtype.ext (Units.ext h)

theorem val_z : zK.1.val = -1 := by simp [zK]
theorem val_mul (g k : K) : (g * k).1.val = g.1.val * k.1.val := rfl

theorem sign_or {g k : K} (e : ZMod 2) (h : g.1.val = (sg e : ℝ) • k.1.val) : g = k ∨ g = zK * k := by
  rcases sg_cases e with h' | h' <;> rw [h'] at h
  · left; apply ext'; simpa using h
  · right; apply ext'; rw [val_mul, val_z]; simpa using h

theorem config : Config zK hK cK sK where
  zz := ext' (by rw [val_mul, val_z]; simp)
  zcomm g := ext' (by rw [val_mul, val_mul, val_z]; simp)
  mul w t := sign_or _ (hM_mul w t)
  anti w t h := ext' (by
    rw [val_mul, val_mul, val_mul, val_z]
    change hM w * hM t = -1 * (hM t * hM w)
    rw [hM_mul, hM_mul, add_comm t w, neg_one_mul, ← neg_smul]
    congr 1
    have : sg (br t.2 w.1) = - sg (br w.2 t.1) := by
      rw [B] at h
      revert h; generalize br t.2 w.1 = a; generalize br w.2 t.1 = b; revert a b; decide
    exact_mod_cast this)
  c3 := ext' cM3
  ch u v := sign_or _ (cM_hM u v)
  s3 p q h := ext' (by simp only [sK, dite_eq_left h]; exact sM3 h)
  sh p q h u v := Or.inl (ext' (by simp only [sK, dite_eq_left h]; exact sM_hM h u v))

theorem zK_ne : zK ≠ 1 := fun h ↦ by
  have := congrFun (congrFun (congrArg (fun g : K ↦ g.1.val) h) 0) 0
  simp only [val_z] at this
  norm_num at this

/-- `K` embeds in no symmetric group on fewer than 96 letters. -/
theorem not_embeds {m : ℕ} (hm : m < 96) : ¬ EmbedsInSym K m := by
  rintro ⟨f, hf⟩
  let _ : MulAction K (Fin m) := MulAction.compHom _ f
  refine zK_ne (hf ?_)
  ext x
  rw [map_one]
  exact congrArg Fin.val (config.fixed (Ω := Fin m) (by simpa using hm) x)

/-- `K` permutes the 96 vectors faithfully. -/
theorem embeds {m : ℕ} (hm : 96 ≤ m) : EmbedsInSym K m := by
  let _ : MulAction K R :=
    { smul := fun g r ↦ ⟨r.1 ᵥ* (g⁻¹).1.val, g.2.2 _ r.2⟩
      one_smul := fun r ↦ Subtype.ext (by change r.1 ᵥ* ((1 : K)⁻¹).1.val = r.1; simp)
      mul_smul := fun g k r ↦ Subtype.ext (by
        change r.1 ᵥ* ((g * k)⁻¹).1.val = (r.1 ᵥ* (k⁻¹).1.val) ᵥ* (g⁻¹).1.val
        rw [Matrix.vecMul_vecMul, _root_.mul_inv_rev, val_mul]) }
  have hfin : Finite R := Set.finite_range _
  have := Fintype.ofFinite R
  have hcard : Fintype.card R ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    refine le_trans (Nat.card_le_card_of_surjective (Set.rangeFactorization fun k x ↦ (rv k x : ℝ))
      Set.rangeFactorization_surjective) (le_trans ?_ hm)
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    norm_num
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨(Equiv.Perm.viaEmbeddingHom ι).comp (MulAction.toPermHom K R), ?_⟩
  refine (Equiv.Perm.viaEmbeddingHom_injective ι).comp ((injective_iff_map_eq_one _).2 fun g hg ↦ ?_)
  refine inv_eq_one.1 (ext' ?_)
  ext z y
  have h1 := congrArg (fun p : Equiv.Perm R ↦ (p ⟨_, ⟨(0, z, 0), rfl⟩⟩).1 y) hg
  change ((fun x ↦ (rv (0, z, 0) x : ℝ)) ᵥ* (g⁻¹).1.val) y = (rv (0, z, 0) y : ℝ) at h1
  simp only [Matrix.vecMul, dotProduct, rv0, sg_zero, one_mul, ite_true, Int.cast_ite, Int.cast_ofNat, Int.cast_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ] at h1
  change (g⁻¹).1.val z y = (1 : Matrix X X ℝ) z y
  rw [Matrix.one_apply]
  by_cases h : z = y
  · rw [ite_eq_left h.symm] at h1; rw [ite_eq_left h]; linarith
  · rw [ite_eq_right (Ne.symm h)] at h1; rw [ite_eq_right h]; linarith

end TwoValued.Counter
