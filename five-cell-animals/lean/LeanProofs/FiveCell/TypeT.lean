import LeanProofs.FiveCell.Plane

/-!
# Type T with half-turns (Proposition 9 of the paper)

Six classes, `ZMod 3 × ZMod 2`: three to separate the cells of the triple, two for the remaining
pair.
-/

namespace FiveCell

variable {G L M : Type*} [AddCommGroup G] [AddCommGroup L] [AddCommGroup M]

/-- Counting form of a tiling: over the cells of all shapes, exactly one centre is in use. -/
theorem tilesBy_of_count {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq G] (a : ι → J → G) (S : ι → G → Bool)
    (h : ∀ g, ∑ i, ∑ j, (S i (g - a i j)).toNat = 1) :
    TilesBy fun i ↦ Finset.univ.image (a i) := by
  classical
  refine ⟨fun i ↦ {p | S i p = true}, fun g ↦ ?_⟩
  have h1 : (Finset.univ.filter fun t : ι × J ↦ S t.1 (g - a t.1 t.2) = true).card = 1 := by
    refine Eq.trans ?_ (h g)
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    cases S i (g - a i j) <;> rfl
  obtain ⟨⟨i, j⟩, ht⟩ := Finset.card_eq_one.1 h1
  have hmem : ∀ t : ι × J, S t.1 (g - a t.1 t.2) = true ↔ t = (i, j) := fun t ↦ by
    simpa using Finset.ext_iff.1 ht t
  refine ⟨(i, a i j), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (hmem (i, j)).2 rfl⟩, ?_⟩
  rintro ⟨i', b⟩ ⟨hb, hS⟩
  simp only at hb hS
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hb
  have h2 := (hmem (i', j')).1 hS
  simp only [Prod.mk.injEq] at h2
  rw [h2.1, h2.2]

/-- Prescribed colour changes `ψ x` along the steps `φ x`, for colours in any abelian group. The
only condition is that a zero step changes nothing. -/
theorem exists_colouring_of_ker (φ : L →+ G) (ψ : L →+ M) (h : ∀ x, φ x = 0 → ψ x = 0) :
    ∃ c : G → M, ∀ g x, c (g + φ x) = c g + ψ x := by
  let rep : G → G := fun g ↦ (QuotientAddGroup.mk (s := φ.range) g).out
  have hrep : ∀ g, ∃ x, g = rep g + φ x := fun g ↦ by
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientAddGroup.mk_out_eq_add φ.range g
    exact ⟨-x, by simp only [rep, hx]; simp⟩
  have hinv : ∀ g x, rep (g + φ x) = rep g := fun g x ↦ by
    have : (QuotientAddGroup.mk (g + φ x) : G ⧸ φ.range) = QuotientAddGroup.mk g :=
      QuotientAddGroup.eq.2 ⟨-x, by simp⟩
    simp only [rep, this]
  choose s hs using hrep
  refine ⟨fun g ↦ ψ (s g), fun g x ↦ ?_⟩
  have h1 := hs (g + φ x)
  rw [hinv] at h1
  have h2 : φ (s (g + φ x) - s g - x) = 0 := by
    have h3 : φ (s (g + φ x)) = g + φ x - rep g := by nth_rewrite 2 [h1]; abel
    have h4 : φ (s g) = g - rep g := by nth_rewrite 2 [hs g]; abel
    rw [map_sub, map_sub, h3, h4]; abel
  have h5 := h _ h2
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h5
  exact h5

/-- A tiling of a subgroup by `A` and `-A` gives one of the whole group. -/
theorem TilesHalf.map [DecidableEq G] [DecidableEq L] {A : Finset L} (h : TilesHalf A)
    (φ : L →+ G) (hφ : Function.Injective φ) : TilesHalf (A.image φ) := by
  refine (TilesBy.map h φ hφ).extend id fun i ↦ ?_
  by_cases hi : i = 0
  · simp [hi]
  · simp only [id, hi, ite_false, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ by simp

/-! ### The tiling rule -/

/-- Which copies are used: `A` (`k = 0`) and `-A` (`k = 1`), by the label and the class of the
centre. -/
def rule (k : Fin 2) (r : ZMod 5) (s : ZMod 3 × ZMod 2) : Bool :=
  if k = 0 then (r = 0 && s = (0, 0)) || (r = -2 && (s = (1, 0) || s = (-1, 1)))
  else (r = 0 && s = (0, 1)) || (r = 2 && (s = (1, 0) || s = (-1, 1)))

/-- The number of cells that cover a point with label `r` and class `s`. The classes `s₀` and `s₁`
seen one layer down and up agree with `s` except where the labels wrap round. -/
theorem rule_count : ∀ (r : ZMod 5) (s s₀ s₁ : ZMod 3 × ZMod 2), (r ≠ -2 → s₀ = s) →
    (r ≠ 2 → s₁ = s) →
    ((rule 0 r s).toNat + (rule 0 r (s - (1, 0))).toNat + (rule 0 r (s + (1, 0))).toNat +
      (rule 0 (r - 1) s₀).toNat + (rule 0 (r - 1) (s₀ - (0, 1))).toNat) +
    ((rule 1 r s).toNat + (rule 1 r (s + (1, 0))).toNat + (rule 1 r (s - (1, 0))).toNat +
      (rule 1 (r + 1) s₁).toNat + (rule 1 (r + 1) (s₁ + (0, 1))).toNat) = 1 := by decide

/-- The construction, given the form and the six classes. -/
theorem tilesHalf_of_classes [DecidableEq G] (f : G →+ ZMod 5) (u v b d : G) (hu : f u = 0)
    (hv : f v = 0) (hd : f d = 0) (hb : f b = 1) (c : G → ZMod 3 × ZMod 2)
    (cu : ∀ g, c (g + u) = c g + (1, 0)) (cv : ∀ g, c (g + v) = c g - (1, 0))
    (cd : ∀ g, c (g + d) = c g + (0, 1)) : TilesHalf {0, u, v, b, b + d} := by
  -- the layer of a point is its label, read in `-2, ..., 2`
  let e : G → ZMod 3 × ZMod 2 := fun g ↦ c (g - (f g).valMinAbs • b)
  have step : ∀ x t, f x = 0 → (∀ g, c (g + x) = c g + t) → ∀ g, e (g + x) = e g + t := by
    intro x t hx hc g
    simp only [e, map_add, hx, add_zero]
    rw [← hc]; congr 1; abel
  have back : ∀ x t, f x = 0 → (∀ g, c (g + x) = c g + t) → ∀ g, e (g - x) = e g - t := by
    intro x t hx hc g
    have := step x t hx hc (g - x)
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have cv' : ∀ g, c (g + v) = c g + -(1, 0) := fun g ↦ by rw [cv, sub_eq_add_neg]
  have v1 : ∀ r : ZMod 5, r ≠ -2 → (r - 1).valMinAbs = r.valMinAbs - 1 := by decide
  have v2 : ∀ r : ZMod 5, r ≠ 2 → (r + 1).valMinAbs = r.valMinAbs + 1 := by decide
  have eb : ∀ g, f g ≠ -2 → e (g - b) = e g := fun g hg ↦ by
    simp only [e, map_sub, hb, v1 _ hg, sub_smul, one_smul]; congr 1; abel
  have eb' : ∀ g, f g ≠ 2 → e (g + b) = e g := fun g hg ↦ by
    simp only [e, map_add, hb, v2 _ hg, add_smul, one_smul]; congr 1; abel
  have key := tilesBy_of_count (ι := Fin 2) (J := Fin 5)
    (fun k ↦ if k = 0 then ![0, u, v, b, b + d] else ![-0, -u, -v, -b, -(b + d)])
    (fun k g ↦ rule k (f g) (e g)) (fun g ↦ by
      have h := rule_count (f g) (e g) (e (g - b)) (e (g + b)) (eb g) (eb' g)
      refine Eq.trans ?_ h
      simp only [Fin.sum_univ_two, Fin.sum_univ_five, ite_true, one_ne_zero, ite_false,
        Matrix.cons_val, neg_zero, sub_zero, sub_neg_eq_add, map_sub, map_add,
        map_neg, map_zero, ← sub_eq_add_neg, hu, hv, hd, hb,
        add_zero, ← sub_sub, ← add_assoc, back u _ hu cu, back v _ hv cv', back d _ hd cd,
        step u _ hu cu, step v _ hv cv', step d _ hd cd])
  refine key.extend (fun k ↦ if k = 0 then 0 else 1) fun k ↦ ?_
  have fin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases fin2 k with rfl | rfl
  · ext x; simp [Fin.exists_fin_succ, eq_comm]
  · ext x; simp [Fin.exists_fin_succ, eq_comm]

/-! ### The statement -/

/-- Two vectors orthogonal to the same nonzero vector product are parallel. -/
theorem parallel_of_orthogonal {x y z a c m n₁ n₂ n₃ : ℤ} (hn : n₁ ≠ 0 ∨ n₂ ≠ 0 ∨ n₃ ≠ 0)
    (h1 : x * n₂ = y * n₁) (h2 : x * n₃ = z * n₁) (h3 : y * n₃ = z * n₂)
    (k1 : a * n₂ = c * n₁) (k2 : a * n₃ = m * n₁) (k3 : c * n₃ = m * n₂) :
    x * c = y * a ∧ x * m = z * a ∧ y * m = z * c := by
  rcases hn with h | h | h
  · refine ⟨mul_right_cancel₀ h ?_, mul_right_cancel₀ h ?_, mul_right_cancel₀ h ?_⟩
    · linear_combination a * h1 - x * k1
    · linear_combination a * h2 - x * k2
    · refine mul_right_cancel₀ h ?_
      linear_combination -m * n₁ * h1 + c * n₁ * h2 - x * n₂ * k2 + x * n₃ * k1
  · refine ⟨mul_right_cancel₀ h ?_, mul_right_cancel₀ h ?_, mul_right_cancel₀ h ?_⟩
    · linear_combination c * h1 - y * k1
    · refine mul_right_cancel₀ h ?_
      linear_combination m * n₂ * h1 + a * n₂ * h3 - y * n₃ * k1 - y * n₁ * k3
    · linear_combination c * h3 - y * k3
  · refine ⟨mul_right_cancel₀ h ?_, mul_right_cancel₀ h ?_, mul_right_cancel₀ h ?_⟩
    · refine mul_right_cancel₀ h ?_
      linear_combination c * n₃ * h2 - a * n₃ * h3 + z * n₁ * k3 - z * n₂ * k2
    · linear_combination m * h2 - z * k2
    · linear_combination m * h3 - z * k3

/-- **Proposition 9.** `A = {0, u, v, b, b + d}`, where `0, u, v` agree modulo `5 G`; the vectors
`u, v, d` span a plane and `a u + c v + m d = 0` is their primitive relation. -/
theorem proposition_nine (u v b d : ℤ × ℤ) (a c m : ℤ)
    (hu : InFive {0, u, v, b, b + d} u) (hv : InFive {0, u, v, b, b + d} v)
    (hspan : det u v ≠ 0 ∨ det u d ≠ 0 ∨ det v d ≠ 0) (hrel : a • u + c • v + m • d = 0)
    (hprim : Int.gcd (Int.gcd a c) m = 1) (h3 : a ≡ c [ZMOD 3]) (hm : Even m) :
    TilesHalf {0, u, v, b, b + d} := by
  set A : Finset (ℤ × ℤ) := {0, u, v, b, b + d} with hA
  have hsub : ∀ x ∈ A, x ∈ diffGroup A := fun x hx ↦
    AddSubgroup.subset_closure ⟨x, hx, 0, by simp [hA], by simp⟩
  let u' : diffGroup A := ⟨u, hsub u (by simp [hA])⟩
  let v' : diffGroup A := ⟨v, hsub v (by simp [hA])⟩
  let b' : diffGroup A := ⟨b, hsub b (by simp [hA])⟩
  let d' : diffGroup A := ⟨b + d, hsub (b + d) (by simp [hA])⟩ - b'
  have hd' : (d' : ℤ × ℤ) = d := by simp [d', b']
  -- the form
  obtain ⟨κ, hκ, -⟩ : ∃ κ : diffGroup A →+ V, Function.Surjective κ ∧
      ∀ g, κ g = 0 → ∃ g' : diffGroup A, g = 5 • g' := by
    rcases hspan with h | h | h
    · exact exists_coordinates _ u'.2 v'.2 h
    · exact exists_coordinates _ u'.2 (hd' ▸ d'.2) h
    · exact exists_coordinates _ v'.2 (hd' ▸ d'.2) h
  have five : ∀ x : V, 5 • x = 0 := by decide
  have ku : κ u' = 0 := by
    obtain ⟨g, hg, e⟩ := hu
    rw [show u' = 5 • (⟨g, hg⟩ : diffGroup A) from Subtype.ext e, map_nsmul, five]
  have kv : κ v' = 0 := by
    obtain ⟨g, hg, e⟩ := hv
    rw [show v' = 5 • (⟨g, hg⟩ : diffGroup A) from Subtype.ext e, map_nsmul, five]
  -- a form that vanishes on `b` and `b + d` vanishes everywhere
  have indep : ∀ j, ¬(form (dir j) (κ b') = 0 ∧ form (dir j) (κ (b' + d')) = 0) := by
    rintro j ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := dir_ne_zero j
    obtain ⟨g, rfl⟩ := hκ x
    let f : diffGroup A →+ ZMod 5 := (form (dir j)).comp κ
    have all : ∀ y (hy : y ∈ A), f ⟨y, hsub y hy⟩ = 0 := by
      intro y hy
      have hy' := hy
      simp only [hA, Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl | rfl | rfl | rfl
      · exact map_zero f
      · change form (dir j) (κ u') = 0; rw [ku, map_zero]
      · change form (dir j) (κ v') = 0; rw [kv, map_zero]
      · exact h1
      · rw [← h2]
        refine congrArg f (Subtype.ext ?_)
        simp [hd', b']
    have : ∀ y (hy : y ∈ diffGroup A), f ⟨y, hy⟩ = 0 := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨p, hp, q, hq, rfl⟩ := hy
        have := map_sub f ⟨p, hsub p hp⟩ ⟨q, hsub q hq⟩
        rw [all p hp, all q hq, sub_zero] at this
        exact this
      | zero => exact map_zero f
      | add y z hy hz h1 h2 =>
        have := map_add f ⟨y, hy⟩ ⟨z, hz⟩
        rw [h1, h2, add_zero] at this
        exact this
      | neg y hy h1 =>
        have := map_neg f ⟨y, hy⟩
        rw [h1, neg_zero] at this
        exact this
    exact hx (this g g.2)
  obtain ⟨f, fu, fv, fb, fd⟩ : ∃ f : diffGroup A →+ ZMod 5, f u' = 0 ∧ f v' = 0 ∧ f b' = 1 ∧
      f d' = 0 := by
    obtain ⟨i, hi⟩ := dir_exists (κ b')
    obtain ⟨j, hj⟩ := dir_exists (κ (b' + d'))
    have hi' : form (dir i) (κ (b' + d')) ≠ 0 := fun h ↦ indep i ⟨hi, h⟩
    have hj' : form (dir j) (κ b') ≠ 0 := fun h ↦ indep j ⟨h, hj⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have inv : ∀ x : ZMod 5, x ≠ 0 → x⁻¹ * x = 1 := fun x hx ↦ inv_mul_cancel₀ hx
    let f : diffGroup A →+ ZMod 5 :=
      (AddMonoidHom.mulLeft (form (dir i) (κ (b' + d')))⁻¹).comp ((form (dir i)).comp κ) +
      (AddMonoidHom.mulLeft (form (dir j) (κ b'))⁻¹).comp ((form (dir j)).comp κ)
    have hf : ∀ x, f x = (form (dir i) (κ (b' + d')))⁻¹ * form (dir i) (κ x) +
      (form (dir j) (κ b'))⁻¹ * form (dir j) (κ x) := fun x ↦ rfl
    have h1 : f b' = 1 := by rw [hf, hi, mul_zero, zero_add, inv _ hj']
    have h2 : f (b' + d') = 1 := by rw [hf, hj, mul_zero, add_zero, inv _ hi']
    refine ⟨f, by rw [hf, ku]; simp, by rw [hf, kv]; simp, h1, ?_⟩
    rwa [map_add, h1, add_eq_left] at h2
  -- the classes
  let φ : ℤ × ℤ × ℤ →+ diffGroup A :=
    { toFun := fun x ↦ x.1 • u' + x.2.1 • v' + x.2.2 • d'
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  let ψ : ℤ × ℤ × ℤ →+ ZMod 3 × ZMod 2 :=
    { toFun := fun x ↦ (((x.1 - x.2.1 : ℤ) : ZMod 3), ((x.2.2 : ℤ) : ZMod 2))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; push_cast
        exact Prod.ext (by simp only; ring) rfl }
  obtain ⟨col, hcol⟩ := exists_colouring_of_ker φ ψ (by
    rintro ⟨x, y, z⟩ h
    have h' : x • u + y • v + z • d = 0 := by
      have := congrArg Subtype.val h
      simpa [φ, u', v', hd'] using this
    have r1 : x * u.1 + y * v.1 + z * d.1 = 0 := by simpa using congrArg Prod.fst h'
    have r2 : x * u.2 + y * v.2 + z * d.2 = 0 := by simpa using congrArg Prod.snd h'
    have q1 : a * u.1 + c * v.1 + m * d.1 = 0 := by simpa using congrArg Prod.fst hrel
    have q2 : a * u.2 + c * v.2 + m * d.2 = 0 := by simpa using congrArg Prod.snd hrel
    obtain ⟨p1, p2, p3⟩ := parallel_of_orthogonal (x := x) (y := y) (z := z) (a := a) (c := c)
      (m := m) (n₁ := det v d) (n₂ := -det u d) (n₃ := det u v)
      (by rcases hspan with h | h | h
          · exact .inr (.inr h)
          · exact .inr (.inl (neg_ne_zero.2 h))
          · exact .inl h)
      (by unfold det; linear_combination d.1 * r2 - d.2 * r1)
      (by unfold det; linear_combination v.2 * r1 - v.1 * r2)
      (by unfold det; linear_combination u.1 * r2 - u.2 * r1)
      (by unfold det; linear_combination d.1 * q2 - d.2 * q1)
      (by unfold det; linear_combination v.2 * q1 - v.1 * q2)
      (by unfold det; linear_combination u.1 * q2 - u.2 * q1)
    -- so `(x, y, z)` is a multiple of `(a, c, m)`
    have bez : ∃ p q r : ℤ, p * a + q * c + r * m = 1 := by
      have b1 := Int.gcd_eq_gcd_ab a c
      have b2 := Int.gcd_eq_gcd_ab (Int.gcd a c) m
      rw [hprim] at b2
      refine ⟨Int.gcdA a c * Int.gcdA (Int.gcd a c) m, Int.gcdB a c * Int.gcdA (Int.gcd a c) m,
        Int.gcdB (Int.gcd a c) m, ?_⟩
      push_cast at b2
      linear_combination -b2 - Int.gcdA (Int.gcd a c) m * b1
    obtain ⟨p, q, r, hb⟩ := bez
    obtain ⟨t, t1, t2, t3⟩ : ∃ t, x = t * a ∧ y = t * c ∧ z = t * m :=
      ⟨p * x + q * y + r * z, by linear_combination -x * hb + q * p1 + r * p2,
        by linear_combination -y * hb - p * p1 + r * p3,
        by linear_combination -z * hb - p * p2 - q * p3⟩
    refine Prod.ext ?_ ?_
    · change ((x - y : ℤ) : ZMod 3) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, t1, t2, ← mul_sub]
      exact Dvd.dvd.mul_left (by simpa using h3.symm.dvd) _
    · change ((z : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, t3]
      exact Dvd.dvd.mul_left (by simpa using hm.two_dvd) _)
  have main := tilesHalf_of_classes f u' v' b' d' fu fv fd fb col
    (fun g ↦ by
      have := hcol g (1, 0, 0)
      simp only [φ, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul, one_smul,
        add_zero] at this
      rw [this]; congr 1)
    (fun g ↦ by
      have := hcol g (0, 1, 0)
      simp only [φ, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul, one_smul, zero_add,
        add_zero] at this
      rw [this, sub_eq_add_neg (col g)]; congr 1)
    (fun g ↦ by
      have := hcol g (0, 0, 1)
      simp only [φ, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul, one_smul, zero_add,
        add_zero] at this
      rw [this]; congr 1)
  have := main.map (diffGroup A).subtype Subtype.val_injective
  convert this using 1
  simp [Finset.image_insert, hd', hA, u', v', b']

end FiveCell
