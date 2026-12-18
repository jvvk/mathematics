import LeanProofs.Lidbetter.AGL

/-!
# Lidbetter's two-target box search: an optimal Searcher of support `n²` when `2m+1` is prime

Section `Footrule`: for a prime `ℓ = 2m+1` let `‖u‖ = min(u, ℓ - u)` on `ZMod ℓ`. For
`r ∉ {0, 1, -1}`, `N r = ∑_u min(‖u‖, ‖r u‖)` satisfies `3 N r = 2 m (m+1)` (the footrule
identity), proved by the functional equation `N(γ r) + 2 N r = 2 m (m+1)` with `γ r = (1+r)/(1-r)`,
`γ (γ r) = -1/r`.

Section `Rankings`: box `z ∈ Fin m` is `z + 1 ∈ ZMod ℓ`, and `σ_v(z) = ‖v z‖` for `v ∈ {1, …, m}`.
Each `σ_v` is a ranking, `σ_v(z) = σ_z(v)`, and `gap_balance` gives the mean larger rank.

Section `Strategy`: the four words of `AGL` with weights `λ(1-μ), λμ, (1-λ)(1-μ), (1-λ)μ`, and
independent `v_P, v_Q` uniform on `{1, …, m}`: `4 m² = n²` orders. The game, its criterion, the word
positions, the rank costs, the closed forms and the identities for `λ, μ` are reused from `AGL`.

Deviations from the note. The footrule identity is proved over all of `ZMod ℓ` (`3 N r = 2 m (m+1)`)
and halved only where gap balance needs it, which avoids the step through `|A - ‖r A‖|`. Gap balance
is stated through `max` of the ranks, the form the same-class costs use. `v` runs over `1, …, m`
rather than all of `ℓ^*`, which gives the support `n²` directly.
-/

set_option linter.unusedSectionVars false

namespace Lidbetter.Fold

open Finset Lidbetter.AGL

section Footrule

variable {m : ℕ}

/-- The folded residue `‖u‖ = min(u, ℓ - u)`: the distance from `u` to `0` in `ZMod (2m+1)`. -/
def fold (u : ZMod (2 * m + 1)) : ℕ := min u.val (2 * m + 1 - u.val)

lemma val_lt' (u : ZMod (2 * m + 1)) : u.val < 2 * m + 1 := ZMod.val_lt u

lemma fold_le (u : ZMod (2 * m + 1)) : fold u ≤ m := by
  have := val_lt' u; unfold fold; omega

lemma fold_neg (u : ZMod (2 * m + 1)) : fold (-u) = fold u := by
  unfold fold
  rw [ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have := val_lt' u; omega

lemma fold_natCast {k : ℕ} (hk : k ≤ m) : fold (k : ZMod (2 * m + 1)) = k := by
  unfold fold
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

lemma eq_or_neg (u : ZMod (2 * m + 1)) :
    u = (fold u : ZMod (2 * m + 1)) ∨ u = -(fold u : ZMod (2 * m + 1)) := by
  have hv := val_lt' u
  by_cases h : u.val ≤ m
  · left
    have : fold u = u.val := by unfold fold; omega
    rw [this, ZMod.natCast_zmod_val]
  · right
    have : fold u = 2 * m + 1 - u.val := by unfold fold; omega
    rw [this, Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

lemma fold_eq_zero {u : ZMod (2 * m + 1)} : fold u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rcases eq_or_neg u with hu | hu <;> rw [hu, h] <;> simp
  · rintro rfl; simp [fold]

lemma fold_inj {x y : ZMod (2 * m + 1)} (h : fold x = fold y) : x = y ∨ x = -y := by
  rcases eq_or_neg x with hx | hx <;> rcases eq_or_neg y with hy | hy
  · left; rw [hx, hy, h]
  · right; rw [hx, hy, h, neg_neg]
  · right; rw [hx, hy, h]
  · left; rw [hx, hy, h]

lemma fold_sub_cast {A B : ℕ} (hA : A ≤ m) (hB : B ≤ m) :
    fold ((A : ZMod (2 * m + 1)) - (B : ZMod (2 * m + 1))) = max A B - min A B := by
  rcases le_total B A with h | h
  · rw [← Nat.cast_sub h, fold_natCast (by omega)]; omega
  · rw [show (A : ZMod (2 * m + 1)) - B = -((B - A : ℕ) : ZMod (2 * m + 1)) by
      rw [Nat.cast_sub h]; ring, fold_neg, fold_natCast (by omega)]
    omega

lemma fold_add_cast {A B : ℕ} (hA : A ≤ m) (hB : B ≤ m) :
    fold ((A : ZMod (2 * m + 1)) + (B : ZMod (2 * m + 1))) = min (A + B) (2 * m + 1 - (A + B)) := by
  rw [← Nat.cast_add]
  unfold fold
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- The distance identity `|‖x‖ - ‖y‖| = min(‖x - y‖, ‖x + y‖)`, additive form. -/
lemma dist_identity (x y : ZMod (2 * m + 1)) :
    fold x + fold y = 2 * min (fold x) (fold y) + min (fold (x - y)) (fold (x + y)) := by
  have hA := fold_le x
  have hB := fold_le y
  rcases eq_or_neg x with hx | hx <;> rcases eq_or_neg y with hy | hy <;>
    generalize fold x = A at hx hA ⊢ <;> generalize fold y = B at hy hB ⊢ <;> subst hx hy
  · rw [fold_sub_cast hA hB, fold_add_cast hA hB]; omega
  · rw [sub_neg_eq_add, show (A : ZMod (2 * m + 1)) + -B = A - B by ring,
      fold_sub_cast hA hB, fold_add_cast hA hB]; omega
  · rw [show -(A : ZMod (2 * m + 1)) - B = -(A + B) by ring,
      show -(A : ZMod (2 * m + 1)) + B = -(A - B) by ring, fold_neg, fold_neg,
      fold_sub_cast hA hB, fold_add_cast hA hB]; omega
  · rw [show -(A : ZMod (2 * m + 1)) - -B = -(A - B) by ring,
      show -(A : ZMod (2 * m + 1)) + -B = -(A + B) by ring, fold_neg, fold_neg,
      fold_sub_cast hA hB, fold_add_cast hA hB]; omega

/-- A sum over `ZMod (2m+1)` splits into `0`, the halves `1, …, m` and their negatives. -/
lemma sum_half (f : ZMod (2 * m + 1) → ℕ) :
    ∑ u, f u =
      f 0 + ∑ k ∈ range m, (f ((k + 1 : ℕ)) + f (-((k + 1 : ℕ) : ZMod (2 * m + 1)))) := by
  have h1 : ∑ u, f u = ∑ k ∈ range (2 * m + 1), f (k : ZMod (2 * m + 1)) := by
    refine sum_nbij' (fun u => u.val) (fun k => (k : ZMod (2 * m + 1))) ?_ ?_ ?_ ?_ ?_
    · intro u _; simpa using val_lt' u
    · intro _ _; exact mem_univ _
    · intro u _; exact ZMod.natCast_zmod_val u
    · intro k hk; simp only [mem_range] at hk
      exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt hk)
    · intro u _; rw [ZMod.natCast_zmod_val]
  have split : ∀ g : ℕ → ℕ, ∑ k ∈ range (2 * m + 1), g k =
      g 0 + ∑ k ∈ range m, (g (k + 1) + g (2 * m - k)) := by
    intro g
    rw [sum_range_succ', show 2 * m = m + m by ring, sum_range_add, add_comm, sum_add_distrib]
    congr 2
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hk
    congr 1; omega
  rw [h1, split]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  congr 2
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    show 2 * m - k + (k + 1) = 2 * m + 1 by omega, ZMod.natCast_self]

lemma sum_two_succ (m : ℕ) : ∑ k ∈ range m, 2 * (k + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

lemma sum_fold : ∑ u : ZMod (2 * m + 1), fold u = m * (m + 1) := by
  rw [sum_half, ← sum_two_succ]
  simp only [fold_neg]
  rw [show fold (0 : ZMod (2 * m + 1)) = 0 from fold_eq_zero.mpr rfl, zero_add]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  rw [fold_natCast (by omega)]; ring

variable [Fact (Nat.Prime (2 * m + 1))]

lemma sum_mul_left {c : ZMod (2 * m + 1)} (hc : c ≠ 0) (f : ZMod (2 * m + 1) → ℕ) :
    ∑ u, f (c * u) = ∑ u, f u :=
  Fintype.sum_bijective _ (mulLeft_bijective₀ c hc) _ _ fun _ => rfl

lemma two_ne_zero' : (2 : ZMod (2 * m + 1)) ≠ 0 := by
  intro h
  have hp := (Fact.out : Nat.Prime (2 * m + 1))
  have : ((2 : ℕ) : ZMod (2 * m + 1)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  have hm : m = 0 := by omega
  subst hm
  exact Nat.not_prime_one hp

/-- `N r = ∑_u min(‖u‖, ‖r u‖)`. -/
def Nf (r : ZMod (2 * m + 1)) : ℕ := ∑ u, min (fold u) (fold (r * u))

lemma Nf_neg (r : ZMod (2 * m + 1)) : Nf (-r) = Nf r := by
  unfold Nf; simp only [neg_mul, fold_neg]

lemma Nf_inv {r : ZMod (2 * m + 1)} (hr : r ≠ 0) : Nf r⁻¹ = Nf r := by
  unfold Nf
  rw [← sum_mul_left hr]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul, min_comm]

/-- `γ r = (1 + r) / (1 - r)`. -/
def gam (r : ZMod (2 * m + 1)) : ZMod (2 * m + 1) := (1 + r) / (1 - r)

/-- The functional equation `N(γ r) + 2 N(r) = 2 m (m+1)`. -/
lemma Nf_func {r : ZMod (2 * m + 1)} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    Nf (gam r) + 2 * Nf r = 2 * (m * (m + 1)) := by
  have hs : (1 : ZMod (2 * m + 1)) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have pt : ∀ u : ZMod (2 * m + 1), fold u + fold (r * u) =
      2 * min (fold u) (fold (r * u)) + min (fold ((1 - r) * u)) (fold ((1 + r) * u)) := by
    intro u
    rw [dist_identity u (r * u), show u - r * u = (1 - r) * u by ring,
      show u + r * u = (1 + r) * u by ring]
  have total := congrArg (fun g : ZMod (2 * m + 1) → ℕ => ∑ u, g u) (funext pt)
  simp only [sum_add_distrib, ← mul_sum] at total
  have hr0 : ∑ u : ZMod (2 * m + 1), fold (r * u) = m * (m + 1) := by
    rw [sum_mul_left h0 (f := fold), sum_fold]
  have hg : ∑ u : ZMod (2 * m + 1), min (fold ((1 - r) * u)) (fold ((1 + r) * u)) =
      Nf (gam r) := by
    unfold Nf
    rw [← sum_mul_left hs (f := fun s => min (fold s) (fold (gam r * s)))]
    refine sum_congr rfl fun u _ => ?_
    unfold gam
    rw [← mul_assoc, div_mul_cancel₀ _ hs]
  rw [sum_fold, hr0, hg] at total
  unfold Nf at *
  omega

lemma gam_ne {r : ZMod (2 * m + 1)} (h0 : r ≠ 0) (h1 : r ≠ 1) (hm : r ≠ -1) :
    gam r ≠ 0 ∧ gam r ≠ 1 ∧ gam r ≠ -1 := by
  have hs : (1 : ZMod (2 * m + 1)) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have ha : (1 : ZMod (2 * m + 1)) + r ≠ 0 := fun h => hm (by linear_combination h)
  have h2 := two_ne_zero' (m := m)
  unfold gam
  refine ⟨div_ne_zero ha hs, fun h => ?_, fun h => ?_⟩
  · rw [div_eq_one_iff_eq hs] at h
    exact h0 (by
      have : (2 : ZMod (2 * m + 1)) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2)
  · rw [div_eq_iff hs] at h
    exact h2 (by linear_combination h)

lemma gam_gam {r : ZMod (2 * m + 1)} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    gam (gam r) = -r⁻¹ := by
  have hs : (1 : ZMod (2 * m + 1)) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h2 := two_ne_zero' (m := m)
  have e1 : 1 + gam r = 2 / (1 - r) := by unfold gam; field_simp; ring
  have e2 : 1 - gam r = -(2 * r) / (1 - r) := by unfold gam; field_simp; ring
  have h2r : (2 : ZMod (2 * m + 1)) * r ≠ 0 := mul_ne_zero h2 h0
  rw [gam, e1, e2]
  field_simp

/-- **The footrule identity**, summed over all of `ZMod (2m+1)`: `3 N r = 2 m (m+1)`. -/
theorem three_Nf {r : ZMod (2 * m + 1)} (h0 : r ≠ 0) (h1 : r ≠ 1) (hm : r ≠ -1) :
    3 * Nf r = 2 * (m * (m + 1)) := by
  have e1 := Nf_func h0 h1
  obtain ⟨g0, g1, _⟩ := gam_ne h0 h1 hm
  have e2 := Nf_func g0 g1
  rw [gam_gam h0 h1, Nf_neg, Nf_inv h0] at e2
  generalize m * (m + 1) = T at e1 e2 ⊢
  omega

/-- The footrule identity over the halves: for `x, y ≠ 0` with `y ≠ ± x`,
`3 ∑_{k=1}^m min(‖k x‖, ‖k y‖) = m (m+1)`. -/
lemma sum_min_pair {x y : ZMod (2 * m + 1)} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : y ≠ x)
    (hxy' : y ≠ -x) :
    3 * ∑ k ∈ range m, min (fold (((k + 1 : ℕ) : ZMod (2 * m + 1)) * x))
      (fold (((k + 1 : ℕ) : ZMod (2 * m + 1)) * y)) = m * (m + 1) := by
  set g : ZMod (2 * m + 1) → ℕ := fun u => min (fold (u * x)) (fold (u * y)) with hg
  have hN : ∑ u, g u = Nf (y * x⁻¹) := by
    rw [← sum_mul_left (inv_ne_zero hx) (f := g)]
    unfold Nf
    refine sum_congr rfl fun u _ => ?_
    simp only [hg]
    congr 2
    · field_simp
    · ring
  have hhalf : ∑ u, g u = 2 * ∑ k ∈ range m, g ((k + 1 : ℕ)) := by
    rw [sum_half g]
    have g0 : g 0 = 0 := by
      simp only [hg, zero_mul, show fold (0 : ZMod (2 * m + 1)) = 0 from fold_eq_zero.mpr rfl,
        min_self]
    have gn : ∀ u, g (-u) = g u := fun u => by simp only [hg, neg_mul, fold_neg]
    simp only [g0, gn, zero_add, ← two_mul, mul_sum]
  have r0 : y * x⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero hx)
  have r1 : y * x⁻¹ ≠ 1 := fun h => hxy ((mul_inv_eq_one₀ hx).mp h)
  have rm : y * x⁻¹ ≠ -1 := fun h => hxy' (by rw [(mul_inv_eq_iff_eq_mul₀ hx).mp h]; ring)
  have h3 := three_Nf r0 r1 rm
  rw [← hN, hhalf] at h3
  simp only [hg] at h3
  generalize m * (m + 1) = T at h3 ⊢
  omega

end Footrule

/-! ## The folded rankings -/

section Rankings

variable {m : ℕ} [Fact (Nat.Prime (2 * m + 1))]

/-- Box `z` of a class is the element `z + 1` of `{1, …, m} ⊂ ZMod (2m+1)`. -/
def elt (z : Fin m) : ZMod (2 * m + 1) := ((z + 1 : ℕ) : ZMod (2 * m + 1))

lemma elt_ne_zero (z : Fin m) : elt z ≠ 0 := by
  intro h
  rw [elt, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma elt_add_ne_zero (z z' : Fin m) : elt z + elt z' ≠ 0 := by
  intro h
  rw [elt, elt, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma elt_inj {z z' : Fin m} (h : elt z = elt z') : z = z' := by
  rw [elt, elt, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

/-- `σ_v(z) = ‖v z‖ ∈ {1, …, m}`. -/
def fl (v z : Fin m) : ℕ := fold (elt v * elt z)

lemma fl_pos (v z : Fin m) : 1 ≤ fl v z := by
  have : fl v z ≠ 0 := fun h =>
    mul_ne_zero (elt_ne_zero v) (elt_ne_zero z) (fold_eq_zero.mp h)
  omega

lemma fl_le (v z : Fin m) : fl v z ≤ m := fold_le _

/-- The `0`-based rank `σ_v(z) - 1`. -/
def rank (v z : Fin m) : ℕ := fl v z - 1

lemma rank_lt (v z : Fin m) : rank v z < m := by
  have := fl_pos v z; have := fl_le v z; unfold rank; omega

lemma rank_comm (v z : Fin m) : rank v z = rank z v := by
  unfold rank fl; rw [mul_comm]

lemma rank_inj (v : Fin m) : Function.Injective (rank v) := by
  intro z z' h
  have hp := fl_pos v z; have hp' := fl_pos v z'
  have hf : fl v z = fl v z' := by unfold rank at h; omega
  rcases fold_inj hf with e | e
  · exact elt_inj (mul_left_cancel₀ (elt_ne_zero v) e)
  · rw [← mul_neg] at e
    have := mul_left_cancel₀ (elt_ne_zero v) e
    exact absurd (by rw [this]; ring) (elt_add_ne_zero z' z)

/-- An injective map `Fin m → range m` permutes the ranks. -/
lemma sum_inj_fin {M : Type*} [AddCommMonoid M] (f : Fin m → ℕ) (hf : Function.Injective f)
    (hlt : ∀ z, f z < m) (g : ℕ → M) : ∑ z, g (f z) = ∑ r ∈ range m, g r := by
  rw [← sum_image (s := univ) (g := f) (fun x _ y _ h => hf h)]
  congr 1
  apply eq_of_subset_of_card_le
  · intro r hr
    simp only [mem_image, mem_univ, true_and] at hr
    obtain ⟨z, rfl⟩ := hr
    exact mem_range.mpr (hlt z)
  · rw [card_range, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

lemma sum_rank_right {M : Type*} [AddCommMonoid M] (v : Fin m) (g : ℕ → M) :
    ∑ z, g (rank v z) = ∑ r ∈ range m, g r :=
  sum_inj_fin _ (rank_inj v) (rank_lt v) g

lemma sum_rank_left {M : Type*} [AddCommMonoid M] (z : Fin m) (g : ℕ → M) :
    ∑ v, g (rank v z) = ∑ r ∈ range m, g r := by
  rw [← sum_rank_right z g]
  exact sum_congr rfl fun v _ => by rw [rank_comm]

/-- **Gap balance.** For distinct boxes `z ≠ z'`,
`3 ∑_v max(ρ_v z, ρ_v z') = 2 m (m+1) - 3 m`: the mean of the larger `0`-based rank is
`(2m-1)/3`, as for a uniform random ranking. -/
theorem gap_balance {z z' : Fin m} (h : z ≠ z') :
    3 * ∑ v, max (rank v z) (rank v z') + 3 * m = 2 * (m * (m + 1)) := by
  have hy : elt z' ≠ elt z := fun e => h (elt_inj e).symm
  have hy' : elt z' ≠ -elt z := fun e => elt_add_ne_zero z' z (by rw [e]; ring)
  have hmin := sum_min_pair (elt_ne_zero z) (elt_ne_zero z') hy hy'
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => min (fold (((k + 1 : ℕ) : ZMod (2 * m + 1)) * elt z))
      (fold (((k + 1 : ℕ) : ZMod (2 * m + 1)) * elt z')))] at hmin
  change 3 * ∑ v, min (fl v z) (fl v z') = m * (m + 1) at hmin
  have hfl : ∀ z : Fin m, 2 * ∑ v, fl v z = m * (m + 1) := by
    intro z
    have : ∑ v, fl v z = ∑ v, (rank v z + 1) :=
      sum_congr rfl fun v _ => by have := fl_pos v z; unfold rank; omega
    rw [this, sum_rank_left z (fun r => r + 1), mul_sum, sum_two_succ]
  have pt : ∀ v, max (rank v z) (rank v z') + min (fl v z) (fl v z') + 1 = fl v z + fl v z' := by
    intro v; have := fl_pos v z; have := fl_pos v z'; unfold rank; omega
  have hs := congrArg (fun f : Fin m → ℕ => ∑ v, f v) (funext pt)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  have h1 := hfl z; have h2 := hfl z'
  generalize m * (m + 1) = T at hmin h1 h2 ⊢
  omega

end Rankings

/-! ## The strategy -/

section Strategy

instance : Fintype Word := ⟨{.A, .B, .C, .D}, by intro w; cases w <;> simp⟩

lemma sum_word (f : Word → ℝ) : ∑ w, f w = f .A + f .B + f .C + f .D := by
  rw [show (univ : Finset Word) = {.A, .B, .C, .D} from rfl]
  simp [sum_insert]; ring

lemma cost_symm {X : Type*} [Fintype X] (t : X → ℝ) (pos : X → ℕ) (x y : X) :
    cost t pos x y = cost t pos y x := by
  unfold cost; rw [max_comm]

variable (m : ℕ) [Fact (Nat.Prime (2 * m + 1))] (a b : ℝ)

/-- The word weights of Lemma 5: `λ(1-μ), λμ, (1-λ)(1-μ), (1-λ)μ`. -/
noncomputable def wordWeight : Word → ℝ
  | .A => lam m a b * (1 - mu m a b)
  | .B => lam m a b * mu m a b
  | .C => (1 - lam m a b) * (1 - mu m a b)
  | .D => (1 - lam m a b) * mu m a b

/-- The order of word `w` with P-ranks `σ_{vP}` and Q-ranks `σ_{vQ}`. -/
def fpos (w : Word) (vP vQ : Fin m) : Box (Fin m) → ℕ :=
  Sum.elim (fun i => fP m w (rank vP i)) (fun j => fQ m w (rank vQ j))

/-- Probability of the order `(w, vP, vQ)`. -/
noncomputable def prob (i : Word × Fin m × Fin m) : ℝ := wordWeight m a b i.1 / ((m : ℝ) * m)

def order (i : Word × Fin m × Fin m) : Box (Fin m) → ℕ := fpos m i.1 i.2.1 i.2.2

/-- Expected cost of the strategy when the objects are in `x` and `y`. -/
noncomputable def expected (x y : Box (Fin m)) : ℝ :=
  ∑ i, prob m a b i * cost (times (Fin m) a b) (order m i) x y

variable {m a b}

lemma fpos_injective (w : Word) (vP vQ : Fin m) : Function.Injective (fpos m w vP vQ) := by
  rintro (i | j) (i' | j') h <;> simp only [fpos, Sum.elim_inl, Sum.elim_inr] at h
  · have := rank_lt vP i; have := rank_lt vP i'
    congr 1; apply rank_inj vP
    cases w <;> simp only [fP] at h <;> omega
  · exfalso
    have := rank_lt vP i; have := rank_lt vQ j'
    cases w <;> simp only [fP, fQ] at h <;> omega
  · exfalso
    have := rank_lt vQ j; have := rank_lt vP i'
    cases w <;> simp only [fP, fQ] at h <;> omega
  · have := rank_lt vQ j; have := rank_lt vQ j'
    congr 1; apply rank_inj vQ
    cases w <;> simp only [fQ] at h <;> omega

lemma cost_fpos (w : Word) (vP vQ : Fin m) (x y : Box (Fin m)) :
    cost (times (Fin m) a b) (fpos m w vP vQ) x y =
      a * N m (fP m w) (max (fpos m w vP vQ x) (fpos m w vP vQ y)) +
      b * N m (fQ m w) (max (fpos m w vP vQ x) (fpos m w vP vQ y)) := by
  rw [cost, sum_filter, Fintype.sum_sum_type]
  generalize max (fpos m w vP vQ x) (fpos m w vP vQ y) = M
  simp only [fpos, times, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [N, mul_sum, ← sum_rank_right vP (fun r => a * if fP m w r ≤ M then (1 : ℝ) else 0)]
    exact sum_congr rfl fun i _ => by by_cases h : fP m w (rank vP i) ≤ M <;> simp [h]
  · rw [N, mul_sum, ← sum_rank_right vQ (fun r => b * if fQ m w r ≤ M then (1 : ℝ) else 0)]
    exact sum_congr rfl fun i _ => by by_cases h : fQ m w (rank vQ i) ≤ M <;> simp [h]

lemma cost_PP (w : Word) (vP vQ : Fin m) (z z' : Fin m) :
    cost (times (Fin m) a b) (fpos m w vP vQ) (Sum.inl z) (Sum.inl z') =
      ppF m a b w (rank vP z) (rank vP z') := by
  rw [cost_fpos]; simp only [fpos, Sum.elim_inl]
  exact pp_point a b w (rank_lt _ _) (rank_lt _ _)

lemma cost_QQ (w : Word) (vP vQ : Fin m) (z z' : Fin m) :
    cost (times (Fin m) a b) (fpos m w vP vQ) (Sum.inr z) (Sum.inr z') =
      qqF m a b w (rank vQ z) (rank vQ z') := by
  rw [cost_fpos]; simp only [fpos, Sum.elim_inr]
  exact qq_point a b w (rank_lt _ _) (rank_lt _ _)

lemma cost_PQ (w : Word) (vP vQ : Fin m) (z z' : Fin m) :
    cost (times (Fin m) a b) (fpos m w vP vQ) (Sum.inl z) (Sum.inr z') =
      pqF m a b w (rank vP z) (rank vQ z') := by
  rw [cost_fpos]; simp only [fpos, Sum.elim_inl, Sum.elim_inr]
  exact pq_point a b w (rank_lt _ _) (rank_lt _ _)

/-- Gap balance in the form used: the mean over `v` of a same-class rank cost. -/
lemma sum_pq_max (α β : ℝ) {z z' : Fin m} (h : z ≠ z') :
    ∑ v, pq α β 0 0 0 0 (rank v z) (rank v z') = α * (m * (2 * m - 1) / 3) + m * β := by
  have hg : ∑ v, ((max (rank v z) (rank v z') : ℕ) : ℝ) = m * (2 * m - 1) / 3 := by
    have g := gap_balance (m := m) h
    have g' : (3 : ℝ) * ∑ v, ((max (rank v z) (rank v z') : ℕ) : ℝ) + 3 * m =
        2 * (m * (m + 1)) := by exact_mod_cast g
    linarith
  simp only [pq, zero_mul, add_zero, sum_add_distrib, ← mul_sum, hg, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma tot_pp (w : Word) {z z' : Fin m} (h : z ≠ z') :
    ∑ vP, ∑ vQ, cost (times (Fin m) a b) (fpos m w vP vQ) (Sum.inl z) (Sum.inl z') =
      m * (m * ppAvg m a b w) := by
  simp only [cost_PP, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  congr 1
  cases w <;> simp only [ppF] <;> rw [sum_pq_max _ _ h] <;> simp only [ppAvg] <;> ring

lemma tot_qq (w : Word) {z z' : Fin m} (h : z ≠ z') :
    ∑ vP, ∑ vQ, cost (times (Fin m) a b) (fpos m w vP vQ) (Sum.inr z) (Sum.inr z') =
      m * (m * qqAvg m a b w) := by
  simp only [cost_QQ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  cases w <;> simp only [qqF] <;> rw [sum_pq_max _ _ h] <;> simp only [qqAvg] <;> ring

/-- Mixed pairs: the two ranks are independent and uniform, so all mixed pairs have one total. -/
lemma tot_pq (w : Word) (z z' : Fin m) :
    ∑ vP, ∑ vQ, cost (times (Fin m) a b) (fpos m w vP vQ) (Sum.inl z) (Sum.inr z') =
      mFull m a b w := by
  simp only [cost_PQ]
  rw [← full_closed m a b w, ← sum_rank_left z (fun p => ∑ q ∈ range m, pqF m a b w p q)]
  exact sum_congr rfl fun vP _ => sum_rank_left z' (fun q => pqF m a b w (rank vP z) q)

lemma expected_iter (x y : Box (Fin m)) : expected m a b x y =
    ∑ w, wordWeight m a b w / ((m : ℝ) * m) *
      ∑ vP, ∑ vQ, cost (times (Fin m) a b) (fpos m w vP vQ) x y := by
  unfold expected prob order
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun vP _ => by rw [mul_sum]

lemma expected_comm (x y : Box (Fin m)) : expected m a b x y = expected m a b y x := by
  unfold expected; simp_rw [cost_symm _ _ x y]

lemma value_times' : value (times (Fin m) a b) = m * (a + b) - (m * (m - 1) * (m - 2) *
      (a ^ 3 + b ^ 3) + 3 * m ^ 2 * (m - 1) * (a ^ 2 * b + a * b ^ 2)) /
      (3 * (m * (m - 1) * (a ^ 2 + b ^ 2) + 2 * m ^ 2 * a * b)) := by
  rw [value, pairSum_times, tripleSum_times]
  simp [Fintype.sum_sum_type, times]; ring

lemma wordWeight_sum : ∑ w, wordWeight m a b w = 1 := by
  rw [sum_word]; simp only [wordWeight]; ring

lemma prob_sum (hm : 1 ≤ m) : ∑ i, prob m a b i = 1 := by
  have h0 : (m : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                              linarith
  unfold prob
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  calc _ = ∑ w, wordWeight m a b w := sum_congr rfl fun w _ => by field_simp
    _ = 1 := wordWeight_sum

/-- Mixed pairs, closed. -/
noncomputable def eX : ℝ := ∑ w, wordWeight m a b w / ((m : ℝ) * m) * mFull m a b w

lemma expected_mixed (z z' : Fin m) :
    expected m a b (Sum.inl z) (Sum.inr z') = eX (m := m) (a := a) (b := b) := by
  rw [expected_iter, eX]
  exact sum_congr rfl fun w _ => by rw [tot_pq]

variable (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b)
include hm ha hb

lemma wordWeight_pos (w : Word) : 0 < wordWeight m a b w := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have l0 := lam_pos h2 ha hb; have l1 := lam_lt_one h2 ha hb
  have m0 := mu_pos h2 ha hb; have m1 := mu_lt_one h2 ha hb
  have s0 : 0 < 1 - lam m a b := by linarith
  have s1 : 0 < 1 - mu m a b := by linarith
  cases w
  · exact mul_pos l0 s1
  · exact mul_pos l0 m0
  · exact mul_pos s0 s1
  · exact mul_pos s0 m0

lemma expected_PP {z z' : Fin m} (h : z ≠ z') :
    expected m a b (Sum.inl z) (Sum.inl z') = value (times (Fin m) a b) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (m : ℝ) ≠ 0 := by linarith
  rw [expected_iter]
  simp_rw [tot_pp _ h]
  have : ∀ w, wordWeight m a b w / ((m : ℝ) * m) * (m * (m * ppAvg m a b w)) =
      wordWeight m a b w * ppAvg m a b w := fun w => by field_simp
  simp_rw [this]
  rw [sum_word, value_times']
  simp only [wordWeight]
  linear_combination pp_identity h2 ha hb

lemma expected_QQ {z z' : Fin m} (h : z ≠ z') :
    expected m a b (Sum.inr z) (Sum.inr z') = value (times (Fin m) a b) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (m : ℝ) ≠ 0 := by linarith
  rw [expected_iter]
  simp_rw [tot_qq _ h]
  have : ∀ w, wordWeight m a b w / ((m : ℝ) * m) * (m * (m * qqAvg m a b w)) =
      wordWeight m a b w * qqAvg m a b w := fun w => by field_simp
  simp_rw [this]
  rw [sum_word, value_times']
  simp only [wordWeight]
  linear_combination qq_identity h2 ha hb

/-- The mixed pairs cost the value: forced by the criterion identity. -/
lemma eX_eq_value : eX (m := m) (a := a) (b := b) = value (times (Fin m) a b) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hab := mul_pos ha hb
  have hP : 0 < pairSum (times (Fin m) a b) := by
    rw [pairSum_times]; simp only [Fintype.card_fin]
    have : 0 < (m : ℝ) - 1 := by linarith
    have : (0 : ℝ) < m := by linarith
    positivity
  have hmix := mixture_identity (times (Fin m) a b) hP.ne' (prob m a b) (order m)
    (fun i => fpos_injective i.1 i.2.1 i.2.2) (prob_sum (by omega))
  have hE : ∀ x y, (∑ i, prob m a b i * cost (times (Fin m) a b) (order m i) x y) =
      expected m a b x y := fun _ _ => rfl
  simp_rw [hE] at hmix
  rw [pair_blocks] at hmix
  have b1 : ∑ i : Fin m, ∑ i' : Fin m,
      (if i ≠ i' then expected m a b (Sum.inl i) (Sum.inl i') else 0) =
      m * (m - 1) * value (times (Fin m) a b) := by
    have c := cnt2 (F := Fin m) (value (times (Fin m) a b))
    simp only [Fintype.card_fin] at c
    rw [← c]
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by
      split_ifs with h
      · exact expected_PP hm ha hb h
      · rfl
  have b4 : ∑ j : Fin m, ∑ j' : Fin m,
      (if j ≠ j' then expected m a b (Sum.inr j) (Sum.inr j') else 0) =
      m * (m - 1) * value (times (Fin m) a b) := by
    have c := cnt2 (F := Fin m) (value (times (Fin m) a b))
    simp only [Fintype.card_fin] at c
    rw [← c]
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by
      split_ifs with h
      · exact expected_QQ hm ha hb h
      · rfl
  have b2 : ∑ i : Fin m, ∑ j : Fin m, expected m a b (Sum.inl i) (Sum.inr j) =
      m * (m * eX (m := m) (a := a) (b := b)) := by
    simp_rw [expected_mixed, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b3 : ∑ j : Fin m, ∑ i : Fin m, expected m a b (Sum.inr j) (Sum.inl i) =
      m * (m * eX (m := m) (a := a) (b := b)) := by
    simp_rw [expected_comm (Sum.inr _) (Sum.inl _), expected_mixed, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [b1, b2, b3, b4, pairSum_times] at hmix
  simp only [Fintype.card_fin] at hmix
  have : 2 * a * b * (m : ℝ) ^ 2 *
      (eX (m := m) (a := a) (b := b) - value (times (Fin m) a b)) = 0 := by
    linear_combination hmix
  have hne : 2 * a * b * (m : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    positivity
  have := (mul_eq_zero.mp this).resolve_left hne
  linarith

/-- **Theorem 2, main identity.** For `2m+1` prime, `m ≥ 2` and times `a, b > 0`, the strategy
costs exactly `value (times (Fin m) a b) = T - e₃/e₂` in expectation against every pair of
distinct boxes. -/
theorem expected_eq_value (x y : Box (Fin m)) (hxy : x ≠ y) :
    expected m a b x y = value (times (Fin m) a b) := by
  rcases x with i | j <;> rcases y with i' | j'
  · exact expected_PP hm ha hb (fun h => hxy (h ▸ rfl))
  · rw [expected_mixed, eX_eq_value hm ha hb]
  · rw [expected_comm, expected_mixed, eX_eq_value hm ha hb]
  · exact expected_QQ hm ha hb (fun h => hxy (h ▸ rfl))

/-- **Optimality (Theorem 2).** The strategy is a probability distribution on `4 m² = n²` genuine
orders, it costs `value` against every pair, and no mixed Searcher strategy costs less than `value`
against every pair. -/
theorem optimal :
    (∀ i, 0 ≤ prob m a b i) ∧ (∑ i, prob m a b i = 1) ∧ (∀ i, Function.Injective (order m i)) ∧
    Fintype.card (Word × Fin m × Fin m) = (2 * m) ^ 2 ∧
    (∀ x y : Box (Fin m), x ≠ y → expected m a b x y = value (times (Fin m) a b)) ∧
    (∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (o : ι → Box (Fin m) → ℕ),
      (∀ i, Function.Injective (o i)) → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∃ x y, x ≠ y ∧
        value (times (Fin m) a b) ≤ ∑ i, w i * cost (times (Fin m) a b) (o i) x y) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun i => ?_, prob_sum (by omega), fun i => fpos_injective _ _ _, ?_,
    expected_eq_value hm ha hb, ?_⟩
  · unfold prob
    exact (div_pos (wordWeight_pos hm ha hb _) (by positivity)).le
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card Word = 4 from rfl]
    ring
  · intro ι _ w o ho hw hw1
    have hP : 0 < pairSum (times (Fin m) a b) := by
      rw [pairSum_times]; simp only [Fintype.card_fin]
      have : 0 < (m : ℝ) - 1 := by linarith
      have : (0 : ℝ) < m := by linarith
      have := mul_pos ha hb
      positivity
    exact no_better (times (Fin m) a b) (fun x => by cases x <;> simp [times, ha, hb])
      hP w o ho hw hw1

end Strategy

end Lidbetter.Fold
