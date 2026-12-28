import LeanProofs.FiveCell.TypeT

/-!
# Quarter-turns for the exceptional types (Propositions 10 and 11 of the paper)

`ℤ × ℤ` is read as the Gaussian integers, `rot 1` is multiplication by `i`, and `nu` is the
valuation at `1 + i`. Types T and C are read modulo `5` in `ℤ × ℤ`, as in the paper for animals that
span modulo `5`. The proof of Proposition 11 is shorter than the printed one: the set `X` and the
partitions of `H` are replaced by three colourings with two colours.
-/

namespace FiveCell

/-! ### Reduction modulo five and the quarter-turn -/

/-- Reduction modulo `5`. -/
def red : ℤ × ℤ →+ V where
  toFun z := (z.1, z.2)
  map_zero' := by simp
  map_add' x y := by simp

/-- The quarter-turn as a homomorphism. -/
def quarter : ℤ × ℤ →+ ℤ × ℤ where
  toFun := rot 1
  map_zero' := by simp [rot]
  map_add' x y := by simp only [rot, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]

theorem quarter_apply (z : ℤ × ℤ) : quarter z = (-z.2, z.1) := rfl

theorem form_red (m : V) (z : ℤ × ℤ) : form m (red z) = m.1 * z.1 + m.2 * z.2 := rfl

theorem form_red_quarter (m : V) (z : ℤ × ℤ) :
    form m (red (quarter z)) = m.2 * z.1 - m.1 * z.2 := by
  change m.1 * ((-z.2 : ℤ) : ZMod 5) + m.2 * ((z.1 : ℤ) : ZMod 5) = _
  push_cast; ring

/-- The cells, reduced modulo `5`, do not lie on one line. -/
def SpansFive (A : Finset (ℤ × ℤ)) : Prop :=
  ¬∃ m : V, m ≠ 0 ∧ ∃ t, ∀ x ∈ A, form m (red x) = t

/-- Nonzero vectors with the same direction modulo `5`. -/
def SameDir (x y : ℤ × ℤ) : Prop := red x ≠ 0 ∧ red y ≠ 0 ∧ 5 ∣ det x y

/-! ### The valuation at `1 + i` -/

/-- The largest `k` such that `(1 + i) ^ k` divides `z`, and `⊤` for `z = 0`. -/
noncomputable def nu (z : ℤ × ℤ) : ℕ∞ :=
  emultiplicity (⟨1, 1⟩ : GaussianInt) (⟨z.1, z.2⟩ : GaussianInt)

theorem nu_quarter (z : ℤ × ℤ) : nu (quarter z) = nu z := by
  refine emultiplicity_eq_of_associated_right (Associated.symm ?_)
  refine ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, ?_⟩
  ext <;> simp [quarter_apply]

theorem nu_ne_top {z : ℤ × ℤ} (hz : z ≠ 0) : ∃ k : ℕ, nu z = k := by
  have h : FiniteMultiplicity (⟨1, 1⟩ : GaussianInt) (⟨z.1, z.2⟩ : GaussianInt) := by
    refine FiniteMultiplicity.of_not_isUnit (fun h ↦ ?_) fun h ↦ hz ?_
    · rw [← Zsqrtd.norm_eq_one_iff] at h
      exact absurd h (by decide)
    · exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)
  exact ⟨_, h.emultiplicity_eq_multiplicity⟩

/-- Reduction modulo `(1 + i) ^ (k + 1)` as a colouring: it changes along vectors of valuation `k`
and not along vectors of larger valuation. -/
theorem exists_nu_colouring (k : ℕ) : ∃ c : ℤ × ℤ → ZMod 2,
    (∀ z, nu z = k → ∀ g, c (g + z) = c g + 1) ∧ ∀ z, k < nu z → ∀ g, c (g + z) = c g := by
  let π : GaussianInt := ⟨1, 1⟩
  have hπ : π ≠ 0 := by decide
  let φ : GaussianInt →+ ℤ × ℤ :=
    { toFun := fun w ↦ ((π ^ k * w).re, (π ^ k * w).im)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [mul_add, Zsqrtd.re_add, Zsqrtd.im_add, Prod.mk_add_mk] }
  let ψ : GaussianInt →+ ZMod 2 :=
    { toFun := fun w ↦ ((w.re + w.im : ℤ) : ZMod 2)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Zsqrtd.re_add, Zsqrtd.im_add]; push_cast; ring }
  obtain ⟨c, hc⟩ := exists_colouring_of_ker φ ψ (by
    intro x hx
    have h0 : π ^ k * x = 0 := Zsqrtd.ext (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    rw [(mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hπ), map_zero])
  refine ⟨c, fun z hz g ↦ ?_, fun z hz g ↦ ?_⟩
  · obtain ⟨⟨w, hw⟩, h2⟩ := emultiplicity_eq_coe.1 hz
    have e : φ w = z := Prod.ext (congrArg Zsqrtd.re hw).symm (congrArg Zsqrtd.im hw).symm
    have bit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    rw [← e, hc]
    refine congrArg _ (bit _ fun h ↦ h2 ?_)
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
    refine ⟨⟨t, w.im - t⟩, ?_⟩
    rw [hw, pow_succ, mul_assoc]
    refine congrArg _ (Zsqrtd.ext ?_ ?_)
    · simp only [Zsqrtd.re_mul]; push_cast at ht; linarith
    · simp only [Zsqrtd.im_mul]; ring
  · have hz' : ((k + 1 : ℕ) : ℕ∞) ≤ nu z := by exact_mod_cast Order.add_one_le_of_lt hz
    obtain ⟨w, hw⟩ := pow_dvd_of_le_emultiplicity hz'
    have e : φ (π * w) = z := by
      have : (⟨z.1, z.2⟩ : GaussianInt) = π ^ k * (π * w) := by rw [hw, pow_succ, mul_assoc]
      exact Prod.ext (congrArg Zsqrtd.re this).symm (congrArg Zsqrtd.im this).symm
    rw [← e, hc]
    have : ψ (π * w) = 0 := by
      change (((π * w).re + (π * w).im : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨w.re, by simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, π]; push_cast; ring⟩
    rw [this, add_zero]

/-! ### Proposition 10 -/

/-- Moving the cell `w` back to its place. -/
theorem image_back (φ : ℤ × ℤ →+ ℤ × ℤ) (p q u v w : ℤ × ℤ) :
    ({0, φ (p - w), φ (q - w), φ (u - w), φ (v - w)} : Finset (ℤ × ℤ)).image (· + φ w) =
      ({p, q, u, v, w} : Finset (ℤ × ℤ)).image φ := by
  simp only [Finset.image_insert, Finset.image_singleton, map_sub, sub_add_cancel, zero_add]
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The common part of the two cases: `A - w` and the quarter-turn of `A - w'`. -/
theorem tilesPlane_of_quarter (p q u v w u' v' w' : ℤ × ℤ) (m : V)
    (hA : ({p, q, u', v', w'} : Finset (ℤ × ℤ)) = {p, q, u, v, w}) (hpq : red p = red q)
    (hC : red u + red v + red w = 3 • red p) (hC' : red u' + red v' + red w' = 3 • red p)
    (huv : form m (red u) = form m (red v))
    (huv' : form m (red (quarter u')) = form m (red (quarter v')))
    (hx : form m (red p) ≠ form m (red w))
    (hsq : (form m (red (quarter (p - w')))) ^ 2 + (form m (red (p - w))) ^ 2 = 0)
    (c : ℤ × ℤ → ZMod 2) (h1 : ∀ g, c (g + (q - p)) = c g + 1)
    (h2 : ∀ g, c (g + (v - u)) = c g + 1) (h3 : ∀ g, c (g + quarter (q - p)) = c g + 1)
    (h4 : ∀ g, c (g + quarter (v' - u')) = c g + 1) : TilesPlane {p, q, u, v, w} := by
  let f : ℤ × ℤ →+ ZMod 5 := (form m).comp red
  let F : ℤ × ℤ →+ ZMod 5 := f.comp quarter
  have half : ∀ X x : ZMod 5, 2 * X = 3 * x → X = -x := by decide
  have fpq : f p = f q := congrArg (form m) hpq
  have Fpq : F p = F q := by
    have h := hpq
    have e1 : ((p.1 : ℤ) : ZMod 5) = q.1 := congrArg Prod.fst h
    have e2 : ((p.2 : ℤ) : ZMod 5) = q.2 := congrArg Prod.snd h
    change form m (red (quarter p)) = form m (red (quarter q))
    rw [form_red_quarter, form_red_quarter, e1, e2]
  have fC : f u + f v + f w = 3 * f p := by
    have := congrArg (form m) hC
    rw [map_add, map_add, map_nsmul, nsmul_eq_mul] at this
    exact_mod_cast this
  have FC : F u' + F v' + F w' = 3 * F p := by
    have e1 : ((u'.1 : ℤ) : ZMod 5) + v'.1 + w'.1 = 3 * p.1 := by
      have := congrArg Prod.fst hC'; simpa [red, nsmul_eq_mul] using this
    have e2 : ((u'.2 : ℤ) : ZMod 5) + v'.2 + w'.2 = 3 * p.2 := by
      have := congrArg Prod.snd hC'; simpa [red, nsmul_eq_mul] using this
    change form m (red (quarter u')) + form m (red (quarter v')) + form m (red (quarter w')) =
      3 * form m (red (quarter p))
    simp only [form_red_quarter]
    linear_combination m.2 * e1 - m.1 * e2
  have fuv : f u = f v := huv
  have Fuv : F u' = F v' := huv'
  have lu : f (u - w) = -f (p - w) := half _ _ (by
    rw [map_sub, map_sub]; linear_combination fC + fuv)
  have Lu : F (u' - w') = -F (p - w') := half _ _ (by
    rw [map_sub, map_sub]; linear_combination FC + Fuv)
  have labels : ∀ x y : ZMod 5, x ≠ 0 → y ^ 2 + x ^ 2 = 0 → [0, x, -x, y, -y].Nodup := by decide
  have hx' : f (p - w) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.2 hx
  have key := two_copies f (p - w) (q - w) (u - w) (v - w) (quarter (p - w')) (quarter (q - w'))
    (quarter (u' - w')) (quarter (v' - w')) (by rw [map_sub, map_sub, fpq])
    (by rw [map_sub, map_sub, fuv])
    (by change F _ = F _; rw [map_sub, map_sub, Fpq])
    (by change F _ = F _; rw [map_sub, map_sub, Fuv])
    (by
      change [0, f (p - w), f (u - w), F (p - w'), F (u' - w')].Nodup
      rw [lu, Lu]; exact labels _ _ hx' hsq) c
    (by simpa using h1) (by simpa using h2)
    (by simpa [← map_sub] using h3) (by simpa [← map_sub] using h4)
  have key2 := key.translate fun i ↦ if i = 0 then w else quarter w'
  refine key2.extend (fun i ↦ if i = 0 then 0 else 1) fun i ↦ ?_
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact (image_back (AddMonoidHom.id _) p q u v w).symm
  · simp only [hi, ite_false]
    rw [← hA]
    exact (image_back quarter p q u' v' w').symm

/-- `z ↦ det (e, z)` modulo `5`. -/
def normal (e : ℤ × ℤ) : V := (-(e.2 : ZMod 5), (e.1 : ZMod 5))

theorem normal_ne_zero {e : ℤ × ℤ} (h : red e ≠ 0) : normal e ≠ 0 := fun h' ↦ h (by
  have h1 : -((e.2 : ℤ) : ZMod 5) = 0 := congrArg Prod.fst h'
  have h2 : ((e.1 : ℤ) : ZMod 5) = 0 := congrArg Prod.snd h'
  exact Prod.ext h2 (neg_eq_zero.1 h1))

/-- If `form m` agrees on `p, q` and on `u, v`, then the double point is off the row of `w`. -/
theorem ne_of_spans {p q u v w : ℤ × ℤ} {m : V} (hm : m ≠ 0) (hs : SpansFive {p, q, u, v, w})
    (hpq : red p = red q) (hC : red u + red v + red w = 3 • red p)
    (huv : form m (red u) = form m (red v)) : form m (red p) ≠ form m (red w) := by
  intro h
  have half : ∀ X x : ZMod 5, X + X + x = 3 * x → X = x := by decide
  have h1 : form m (red u) = form m (red w) := half _ _ (by
    have := congrArg (form m) hC
    rw [map_add, map_add, map_nsmul, nsmul_eq_mul, ← huv, h] at this
    exact_mod_cast this)
  refine hs ⟨m, hm, form m (red w), fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact h
  · rw [← hpq, h]
  · exact h1
  · rw [← huv, h1]
  · rfl

theorem dvd_cast {x y : ℤ × ℤ} (h : 5 ∣ det x y) : (x.1 : ZMod 5) * y.2 - x.2 * y.1 = 0 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (det x y) 5).2 h
  unfold det at this; push_cast at this; exact this

/-- The colouring for Proposition 10. -/
theorem steps_of_nu {p q x y : ℤ × ℤ} (hpq : p ≠ q) (hx : nu x = nu (q - p))
    (hy : nu y = nu (q - p)) : ∃ c : ℤ × ℤ → ZMod 2, (∀ g, c (g + (q - p)) = c g + 1) ∧
      (∀ g, c (g + -x) = c g + 1) ∧ (∀ g, c (g + quarter (q - p)) = c g + 1) ∧
      ∀ g, c (g + quarter (-y)) = c g + 1 := by
  obtain ⟨k, hk⟩ := nu_ne_top (sub_ne_zero.2 hpq.symm)
  obtain ⟨c, hc, -⟩ := exists_nu_colouring k
  refine ⟨c, hc _ hk, step_neg (hc _ (hx.trans hk)), hc _ ((nu_quarter _).trans hk), ?_⟩
  rw [map_neg]
  exact step_neg (hc _ ((nu_quarter _).trans (hy.trans hk)))

/-- **Proposition 10 (a).** Type C: `p, q` agree modulo `5` and are the centroid of `u, v, w`. The
direction of `u - v` is preserved by the quarter-turn, and `u - v`, `q - p` have the same
valuation. -/
theorem proposition_ten_a (p q u v w : ℤ × ℤ) (hn : [p, q, u, v, w].Nodup)
    (hs : SpansFive {p, q, u, v, w}) (hpq : red p = red q)
    (hC : red u + red v + red w = 3 • red p) (hdir : SameDir (rot 1 (u - v)) (u - v))
    (hnu : nu (u - v) = nu (q - p)) : TilesPlane {p, q, u, v, w} := by
  have hne : p ≠ q := by simp only [List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.1.1
  obtain ⟨c, h1, h2, h3, h4⟩ := steps_of_nu hne hnu hnu
  rw [neg_sub] at h2 h4
  have hN := dvd_cast hdir.2.2
  simp only [rot, Prod.fst_sub, Prod.snd_sub] at hN
  push_cast at hN
  have huv : form (normal (u - v)) (red u) = form (normal (u - v)) (red v) := by
    simp only [form_red, normal, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  refine tilesPlane_of_quarter p q u v w u v w (normal (u - v)) rfl hpq hC hC huv ?_
    (ne_of_spans (normal_ne_zero hdir.2.1) hs hpq hC huv) ?_ c h1 h2 h3 h4
  · simp only [form_red_quarter, normal, Prod.fst_sub, Prod.snd_sub]; push_cast
    linear_combination -hN
  · simp only [form_red_quarter]
    simp only [form_red, normal, Prod.fst_sub, Prod.snd_sub]; push_cast
    linear_combination -(((p.1 : ZMod 5) - w.1) ^ 2 + (p.2 - w.2) ^ 2) * hN

/-- **Proposition 10 (b).** Type C, as in (a): the quarter-turn exchanges the directions of `u - v`
and `u - w` and preserves that of `v - w`, and `u - v`, `u - w`, `q - p` have the same valuation. -/
theorem proposition_ten_b (p q u v w : ℤ × ℤ) (hn : [p, q, u, v, w].Nodup)
    (hs : SpansFive {p, q, u, v, w}) (hpq : red p = red q)
    (hC : red u + red v + red w = 3 • red p) (hdir : SameDir (rot 1 (u - v)) (u - w))
    (hdir' : SameDir (rot 1 (v - w)) (v - w)) (hnu : nu (u - v) = nu (q - p))
    (hnu' : nu (u - w) = nu (q - p)) : TilesPlane {p, q, u, v, w} := by
  have hne : p ≠ q := by simp only [List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.1.1
  obtain ⟨c, h1, h2, h3, h4⟩ := steps_of_nu hne hnu hnu'
  rw [neg_sub] at h2 h4
  have hE := dvd_cast hdir.2.2
  have hN := dvd_cast hdir'.2.2
  simp only [rot, Prod.fst_sub, Prod.snd_sub] at hN hE
  push_cast at hN hE
  have he : red (u - v) ≠ 0 := fun h ↦ hdir.1 (by
    have h1 : (((u - v).1 : ℤ) : ZMod 5) = 0 := congrArg Prod.fst h
    have h2 : (((u - v).2 : ℤ) : ZMod 5) = 0 := congrArg Prod.snd h
    refine Prod.ext ?_ h1
    change ((-(u - v).2 : ℤ) : ZMod 5) = 0
    rw [Int.cast_neg, h2, neg_zero])
  have huv : form (normal (u - v)) (red u) = form (normal (u - v)) (red v) := by
    simp only [form_red, normal, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  have e1 : ((u.1 : ℤ) : ZMod 5) + v.1 + w.1 = 3 * p.1 := by
    have := congrArg Prod.fst hC; simpa [red, nsmul_eq_mul] using this
  have e2 : ((u.2 : ℤ) : ZMod 5) + v.2 + w.2 = 3 * p.2 := by
    have := congrArg Prod.snd hC; simpa [red, nsmul_eq_mul] using this
  refine tilesPlane_of_quarter p q u v w u w v (normal (u - v)) ?_ hpq hC (by rw [← hC]; abel) huv
    ?_ (ne_of_spans (normal_ne_zero he) hs hpq hC huv) ?_ c h1 h2 h3 h4
  · ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · simp only [form_red_quarter, normal, Prod.fst_sub, Prod.snd_sub]; push_cast
    linear_combination -hE
  · -- both labels are those of `v - w`, up to sign
    have k1 : form (normal (u - v)) (red (p - w)) = -form (normal (u - v)) (red (v - w)) := by
      have thr : ∀ X x : ZMod 5, 3 * x = 2 * X → x = -X := by decide
      refine thr _ _ ?_
      simp only [form_red, normal, Prod.fst_sub, Prod.snd_sub]; push_cast
      linear_combination (u.2 - v.2 : ZMod 5) * e1 - (u.1 - v.1 : ZMod 5) * e2
    have k2 : form (normal (u - v)) (red (quarter (p - v))) =
        form (normal (u - v)) (red (quarter (v - w))) := by
      have thr : ∀ X x : ZMod 5, 3 * x = -(2 * X) → x = X := by decide
      refine thr _ _ ?_
      simp only [form_red_quarter, normal, Prod.fst_sub, Prod.snd_sub]; push_cast
      linear_combination -(u.1 - v.1 : ZMod 5) * e1 - (u.2 - v.2 : ZMod 5) * e2 - hE
    rw [k1, k2]
    simp only [form_red_quarter]
    simp only [form_red, normal, Prod.fst_sub, Prod.snd_sub]; push_cast
    linear_combination -(((u.1 : ZMod 5) - v.1) ^ 2 + (u.2 - v.2) ^ 2) * hN

end FiveCell
