import LeanProofs.CubeTiling.Fill
import LeanProofs.CubeTiling.Almost2

/-!
# The deterministic part of the extension theorem (Theorem 5.1)
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

theorem Reg.mono {R : ZMod M → ℝ} {r ω ω' : ℝ} (h : Reg R r ω) (hω : ω ≤ ω') : Reg R r ω' where
  zero_one := h.zero_one
  symm := h.symm
  prod S a b := (h.prod S a b).trans hω
  fourier χ hχ := (h.fourier χ hχ).trans (mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg _))

/-- The indicator, on labels, of a set of slots. -/
noncomputable def ind (P : Finset (ZMod M)) (z : ZMod M) : ℝ := by
  classical exact if rep z ∈ P then 1 else 0

theorem ind_of_mem {P : Finset (ZMod M)} {z : ZMod M} (h : rep z ∈ P) : ind P z = 1 := by
  simp [ind, h]

theorem ind_of_notMem {P : Finset (ZMod M)} {z : ZMod M} (h : rep z ∉ P) : ind P z = 0 := by
  simp [ind, h]

theorem ind_eq_one {P : Finset (ZMod M)} {z : ZMod M} : ind P z = 1 ↔ rep z ∈ P := by
  by_cases h : rep z ∈ P <;> simp [ind, h]

theorem no_fix (h2 : 2 ∣ M) (z : ZMod M) : z ≠ -1 - z := by
  intro h
  have h1 := congrArg (ZMod.castHom h2 (ZMod 2)) h
  simp only [map_sub, map_neg, map_one] at h1
  generalize (ZMod.castHom h2 (ZMod 2)) z = w at h1
  revert w; decide

theorem exists_half (h2 : 2 ∣ M) (z : ZMod M) : ∃ f, rep (2 * f) = rep z := by
  have hz : ((z.val : ℕ) : ZMod M) = z := ZMod.natCast_zmod_val z
  rcases Nat.even_or_odd' z.val with ⟨k, h | h⟩
  · refine ⟨k, ?_⟩
    congr 1; rw [← hz, h]; push_cast; ring
  · refine ⟨-(k + 1), ?_⟩
    rw [← rep_reflect z]
    congr 1; rw [← hz, h]; push_cast; ring

theorem sum_ind (h2 : 2 ∣ M) {P : Finset (ZMod M)} (hP : ∀ h ∈ P, rep h = h) :
    ∑ z, ind P z = 2 * #P := by
  classical
  have h1 : ∑ z, ind P z = #(univ.filter fun z => rep z ∈ P) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun z _ => by by_cases h : rep z ∈ P <;> simp [ind, h]
  have h3 : (univ.filter fun z => rep z ∈ P) = P ∪ P.image fun z => -1 - z := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · intro h
      rcases rep_or z with e | e
      · left; rwa [e] at h
      · right; exact ⟨-1 - z, by rwa [e] at h, by ring⟩
    · rintro (h | ⟨w, h, rfl⟩)
      · rwa [hP z h]
      · rwa [rep_reflect, hP w h]
  have h4 : Disjoint P (P.image fun z => -1 - z) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz'
    have := hP _ hz
    rw [rep_reflect, hP w hw] at this
    exact no_fix h2 w this
  rw [h1, h3, Finset.card_union_of_disjoint h4,
    Finset.card_image_of_injective _ fun a b h => sub_right_injective h]
  push_cast; ring

/-- The average of `I` over the values `A i - z`, `i ∈ J`, when it is known for `R` and all `i`. -/
theorem avg_transfer {R I : ZMod M → ℝ} (hR : ∀ z, R z = 0 ∨ R z = 1) (hI : ∀ z, I z = 0 ∨ I z = 1)
    {A : Fin m → ZMod M} {J : Finset (Fin m)} {r a s D0 : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (z : ZMod M) (h1 : |∑ i, R (A i - z) - m * r| ≤ a) (hD : ∑ w, |R w - I w| ≤ D0)
    (hs : ∀ S : Finset (ZMod M), (#S : ℝ) ≤ D0 → (#(univ.filter fun i => A i ∈ S) : ℝ) ≤ s) :
    |∑ i ∈ J, I (A i - z) - #J * r| ≤ a + s + (m - #J) := by
  classical
  have h01 : ∀ w, |R w - I w| = if R w ≠ I w then 1 else 0 := fun w => by
    rcases hR w with a | a <;> rcases hI w with c | c <;> rw [a, c] <;> norm_num
  let D := univ.filter fun w : ZMod M => R w ≠ I w
  have hDc : (#D : ℝ) ≤ D0 := by
    refine le_trans (le_of_eq ?_) hD
    simp only [h01, D]; rw [Finset.sum_boole]
  have hD' := hs (D.image fun w => w + z) (le_trans (by exact_mod_cast Finset.card_image_le) hDc)
  have a1 : |∑ i ∈ J, R (A i - z) - ∑ i ∈ J, I (A i - z)| ≤ s := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hD')
    refine (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _).trans ?_
    simp only [h01]
    rw [Finset.sum_boole]
    have : (univ.filter fun i => R (A i - z) ≠ I (A i - z)) ⊆
        univ.filter fun i => A i ∈ D.image fun w => w + z := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, mem_image.2 ⟨A i - z, mem_filter.2 ⟨mem_univ _, hi.2⟩, sub_add_cancel _ _⟩⟩
    exact_mod_cast Finset.card_le_card this
  have a3 : ∑ i, R (A i - z) = ∑ i ∈ J, R (A i - z) + ∑ i ∈ univ \ J, R (A i - z) := by
    rw [add_comm]; exact (Finset.sum_sdiff (subset_univ J)).symm
  have hJm : #J ≤ m := by simpa using Finset.card_le_univ J
  have hJm' : (#J : ℝ) ≤ m := by exact_mod_cast hJm
  have a4 : 0 ≤ ∑ i ∈ univ \ J, R (A i - z) ∧ ∑ i ∈ univ \ J, R (A i - z) ≤ m - #J := by
    have hR' : ∀ w, 0 ≤ R w ∧ R w ≤ 1 := fun w => by rcases hR w with a | a <;> rw [a] <;> norm_num
    refine ⟨Finset.sum_nonneg fun i _ => (hR' _).1, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (hR' _).2).trans ?_
    rw [nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (subset_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hJm]
  have a5 : 0 ≤ (m - #J : ℝ) * r ∧ (m - #J : ℝ) * r ≤ m - #J :=
    ⟨mul_nonneg (by linarith) hr0, mul_le_of_le_one_right (by linarith) hr1⟩
  rw [a3] at h1
  rw [abs_le] at a1 h1 ⊢
  constructor <;> linarith [a1.1, a1.2, h1.1, h1.2, a4.1, a4.2, a5.1, a5.2]

/-- The four families of groups together use every slot. -/
theorem assemble {A B : Fin m → ZMod M} {H X Z used X1 X2 : Finset (ZMod M)}
    {GR J' L1 : Finset (Fin m)} (hXH : X ⊆ H) (hZ : Z ⊆ H \ X) (hused : used ⊆ H \ (X ∪ Z))
    (hJ' : J' ⊆ univ \ GR) (hL1 : L1 ⊆ (univ \ GR) \ J') (hX1 : X1 ⊆ X) (hX2 : X2 ⊆ X)
    (hX12 : Disjoint X1 X2) (c0 : Cov A B J' used)
    (c1 : Cov A B L1 ((H \ (X ∪ Z)) \ used ∪ X1))
    (c2 : Cov A B (((univ \ GR) \ J') \ L1) X2)
    (c3 : Cov A B GR (X \ (X1 ∪ X2) ∪ Z)) : Cov A B univ H := by
  classical
  have hu : ∀ v ∈ used, v ∈ H ∧ v ∉ X ∧ v ∉ Z := fun v hv => by
    have := mem_sdiff.1 (hused hv)
    rw [mem_union, not_or] at this; exact this
  have hz : ∀ v ∈ Z, v ∈ H ∧ v ∉ X := fun v hv => mem_sdiff.1 (hZ hv)
  have d12 : ∀ v ∈ X1, v ∉ X2 := fun v h h' => Finset.disjoint_left.1 hX12 h h'
  have e1 := c0.union c1 (Finset.disjoint_sdiff.mono_right hL1) (by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases mem_union.1 hv' with h | h
    · exact (mem_sdiff.1 h).2 hv
    · exact (hu v hv).2.1 (hX1 h))
  have e2 := e1.union c2 (by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have h1 := mem_sdiff.1 hi'
    rcases mem_union.1 hi with h | h
    · exact (mem_sdiff.1 h1.1).2 h
    · exact h1.2 h) (by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases mem_union.1 hv with h | h
    · exact (hu v h).2.1 (hX2 hv')
    rcases mem_union.1 h with h | h
    · exact (mem_sdiff.1 (mem_sdiff.1 h).1).2 (mem_union_left _ (hX2 hv'))
    · exact d12 v h hv')
  have e3 := e2.union c3 (by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rcases mem_union.1 hi with h | h
    · rcases mem_union.1 h with h | h
      · exact (mem_sdiff.1 (hJ' h)).2 hi'
      · exact (mem_sdiff.1 (mem_sdiff.1 (hL1 h)).1).2 hi'
    · exact (mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h).1).1).2 hi') (by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have key : v ∈ Z ∨ (v ∈ X ∧ v ∉ X1 ∧ v ∉ X2) := by
      rcases mem_union.1 hv' with h | h
      · have := mem_sdiff.1 h
        rw [mem_union, not_or] at this; exact Or.inr this
      · exact Or.inl h
    rcases mem_union.1 hv with h | h
    · rcases mem_union.1 h with h | h
      · rcases key with k | k
        · exact (hu v h).2.2 k
        · exact (hu v h).2.1 k.1
      · rcases mem_union.1 h with h | h
        · have h1 := (mem_sdiff.1 (mem_sdiff.1 h).1).2
          rcases key with k | k
          · exact h1 (mem_union_right _ k)
          · exact h1 (mem_union_left _ k.1)
        · rcases key with k | k
          · exact (hz v k).2 (hX1 h)
          · exact k.2.1 h
    · rcases key with k | k
      · exact (hz v k).2 (hX2 h)
      · exact k.2.2 h)
  have g1 : J' ∪ L1 ∪ ((univ \ GR) \ J') \ L1 ∪ GR = univ := by
    ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]; tauto
  have g2 : used ∪ ((H \ (X ∪ Z)) \ used ∪ X1) ∪ X2 ∪ (X \ (X1 ∪ X2) ∪ Z) = H := by
    ext v
    have h1 := hu v
    have h2 := @hX1 v
    have h3 := @hX2 v
    have h4 := @hXH v
    have h5 := hz v
    clear * - h1 h2 h3 h4 h5
    simp only [mem_union, mem_sdiff]
    generalize (v ∈ used) = a at *
    generalize (v ∈ X1) = b at *
    generalize (v ∈ X2) = c at *
    generalize (v ∈ X) = d at *
    generalize (v ∈ Z) = f at *
    generalize (v ∈ H) = g at *
    clear v
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases hf : f <;>
      by_cases hg : g <;> simp_all
  rwa [g1, g2] at e3

/-- A set with many triples is not small. -/
theorem trip_le {X : Finset (ZMod M)} {K : ℝ} (hM3 : 3 ≤ M)
    (h : ∀ b : Fin 3 → ZMod M, Function.Injective b → K ≤ #(trip X b)) : K ≤ 2 * #X := by
  classical
  let b : Fin 3 → ZMod M := fun i => ((i : ℕ) : ZMod M)
  have hinj : Function.Injective b := by
    intro a c h
    have := congrArg ZMod.val h
    simp only [b] at this
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    exact Fin.ext this
  have h2 : #(trip X b) ≤ #X * 2 := by
    refine (Finset.card_le_card (t := X.biUnion fun s => univ.filter fun z : ZMod M =>
      rep (z + b 0) = s) fun z hz => ?_).trans
      (Finset.card_biUnion_le_card_mul _ _ 2 fun s _ => card_rep_eq _ _)
    exact mem_biUnion.2 ⟨_, (mem_filter.1 hz).2.1 0, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have h3 : (#(trip X b) : ℝ) ≤ #X * 2 := by exact_mod_cast h2
  linarith [h b hinj]

set_option maxHeartbeats 1000000 in
/-- **Theorem 5.1, deterministic part.** The hypotheses are what a random bijection provides. -/
theorem extension {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∃ M0 : ℕ, ∀ (M m : ℕ) [NeZero M] (R : ZMod M → ℝ) (H : Finset (ZMod M))
      (A B : Fin m → ZMod M), 2 ∣ M → Reg R r ε → (∀ h ∈ H, rep h = h) → #H = 4 * m →
      ∑ z, |R z - ind H z| ≤ ε * M → (∀ i, A i ≠ -1) → (∀ i, rep (B i) ∉ H) →
      (∀ g, (#(univ.filter fun i => A i = g) : ℝ) ≤ ε * M) →
      (∀ g, (#(univ.filter fun i => B i = g) : ℝ) ≤ ε * M) →
      (∀ g, (#(univ.filter fun i => A i + B i = g) : ℝ) ≤ ε * M) →
      (∀ z, |∑ i, R (A i - z) - m * r| ≤ ε * M) →
      (∀ S : Finset (ZMod M), (#S : ℝ) ≤ η * M →
        (#(univ.filter fun i => A i ∈ S) : ℝ) ≤ r ^ 8 / 100000 * M) →
      M0 ≤ M → Cov A B univ H := by
  classical
  have hr8 : 0 < r ^ 8 := by positivity
  have hr81 : r ^ 8 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr8r : r ^ 8 ≤ r := by simpa using pow_le_pow_of_le_one hr0.le hr1 (show 1 ≤ 8 by norm_num)
  obtain ⟨ρ, hρ0, hρη, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ 1000000 * ρ ≤ r ^ 8 :=
    ⟨min η (r ^ 8 / 1000000), by positivity, min_le_left _ _, by
      have := min_le_right η (r ^ 8 / 1000000); linarith⟩
  obtain ⟨κ, hκ, M1, hflex⟩ := exists_flexible hr0 hr1 (ξ := ρ / 20000) (by positivity)
  obtain ⟨β, hβ⟩ : ∃ β, κ = 1000 * β := ⟨κ / 1000, by ring⟩
  have hβ0 : 0 < β := by linarith
  obtain ⟨θ, hθ, M2, halm⟩ := almost hr0 (δ := β / 100) (by positivity)
  let e := r ^ 8 / 20000
  have he : 0 < e := by positivity
  obtain ⟨ε, hε0, hε1, hε2, hε3, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ ρ ∧ ε ≤ θ ∧ 100 * ε ≤ β ∧ ε ≤ e ^ 2 := by
    refine ⟨min (min (ρ / 4) θ) (min (β / 100) (e ^ 2)), by positivity, ?_, ?_, ?_, ?_⟩
    · have := (min_le_left (min (ρ / 4) θ) (min (β / 100) (e ^ 2))).trans (min_le_left _ _); linarith
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have := (min_le_right (min (ρ / 4) θ) (min (β / 100) (e ^ 2))).trans (min_le_left _ _); linarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, max (max M1 M2) (max ⌈1000000 / ρ⌉₊ ⌈2 / β⌉₊), ?_⟩
  intro M m _ R H A B h2M hreg hHrep hHc hclose hAne hBout hmA hmB hmAB havg hsmall hM0
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have m1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM0)
  have m2 : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM0)
  have m3 : 1000000 ≤ ρ * M := by
    have : (1000000 / ρ : ℝ) ≤ M := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hM0))
    rw [div_le_iff₀ hρ0] at this; linarith
  have m4 : 2 ≤ β * M := by
    have : (2 / β : ℝ) ≤ M := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hM0))
    rw [div_le_iff₀ hβ0] at this; linarith
  -- basic products
  have p1 : 4 * (ε * M) ≤ ρ * M := by nlinarith
  have p2 : 1000000 * (ρ * M) ≤ r ^ 8 * M := by nlinarith
  have p3 : 100 * (ε * M) ≤ β * M := by nlinarith
  have p4 : ε * M ≤ θ * M := by nlinarith
  have p5 : ε * M ≤ e ^ 2 * M := by nlinarith
  have p6 : r ^ 8 * M ≤ r * M := by nlinarith
  have p7 : 0 < ε * M := by positivity
  have hfar : (#(univ.filter fun z => R z = 1 ∧ rep z ∉ H) : ℝ) ≤ ε * M := by
    refine le_trans ?_ hclose
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · rw [h.1, ind_of_notMem h.2]; norm_num
    · exact abs_nonneg _
  have V : Env R r ε H A B (ε * M) (ε * M) :=
    { reg := hreg, r0 := hr0, r1 := hr1, Hrep := hHrep, far := hfar, Ane := hAne, Bout := hBout
      multB := hmB, multAB := hmAB, even := exists_half h2M }
  have hsumR : |∑ z, R z - M * r| ≤ ε * M := by
    have := hreg.translates {0} (by simp)
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one, add_zero, avg, ZMod.card] at this
    have h2 : ∑ z, R z - M * r = M * ((∑ z, R z) / M - r) := by field_simp
    rw [h2, abs_mul, abs_of_pos hM, mul_comm]
    exact mul_le_mul_of_nonneg_right this hM.le
  have hmlow : 62500 * (ρ * M) ≤ m := by
    have h1 : |∑ z, R z - ∑ z, ind H z| ≤ ε * M := by
      rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans hclose
    rw [sum_ind h2M hHrep, hHc] at h1
    push_cast at h1
    have a := (abs_le.1 h1).2; have b := (abs_le.1 hsumR).1
    linarith
  have hmM : m ≤ M := by
    have := Finset.card_le_univ H; rw [ZMod.card, hHc] at this; omega
  -- the flexible set and the reserve
  obtain ⟨X, hXH, hXu, htrip⟩ := hflex M m R ε H A B (ε * M) (ε * M) V m1 (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = #X := ⟨_, rfl⟩
  have hu1 : 20000 * (u : ℝ) ≤ ρ * M := by rw [hu]; linarith
  have hu2 : 500 * (β * M) ≤ u := by
    have hM3 : 3 ≤ M := by
      have : (3 : ℝ) ≤ M := by
        have : ρ ≤ 1 := by linarith
        nlinarith
      exact_mod_cast this
    have h1 := trip_le hM3 htrip
    rw [hβ, ← hu] at h1; linarith
  let b := ⌊β * M⌋₊
  have hb1 : (b : ℝ) ≤ β * M := Nat.floor_le (by positivity)
  have hb2 : β * M ≤ 2 * b := by
    have : β * M < b + 1 := Nat.lt_floor_add_one _; linarith
  have hbu : 8 * b ≤ u := by
    have : 8 * (b : ℝ) ≤ u := by linarith
    exact_mod_cast this
  have hmu : 2001 * u ≤ m := by
    have : 2001 * (u : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨GR, Z, hGR, hZ, hres⟩ := V.reserve u b (by
      have : (3 : ℝ) ≤ u := by linarith
      exact_mod_cast this) hbu X hXH hu.symm (by omega) (by linarith) (by linarith)
  have hXZ : Disjoint X Z := (Finset.disjoint_sdiff.mono_right hZ)
  have hZc : #Z + (u - 4 * b) = 4 * #GR := by
    obtain ⟨X', hX', hX'c⟩ := Finset.exists_subset_card_eq (s := X) (n := u - 4 * b) (by omega)
    have := (hres X' hX' hX'c).card
    rw [Finset.card_union_of_disjoint (hXZ.mono_left hX'), hX'c] at this
    omega
  -- the groups to be placed by rounding
  let P := H \ (X ∪ Z)
  have hXZH : X ∪ Z ⊆ H := union_subset hXH (hZ.trans sdiff_subset)
  have hXZc : #(X ∪ Z) = u + #Z := by rw [Finset.card_union_of_disjoint hXZ, hu]
  have hPc : #P = 4 * (m - #GR - b) := by
    simp only [P]; rw [Finset.card_sdiff_of_subset hXZH, hXZc]; omega
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin m)) \ GR)
    (n := m - #GR - b) (by
      rw [Finset.card_sdiff_of_subset (subset_univ _)]; simp)
  have hPH : P ⊆ H := sdiff_subset
  have hPrep : ∀ h ∈ P, rep h = h := fun h hh => hHrep h (hPH hh)
  have hsumP : ∑ z, |ind H z - ind P z| = 2 * (u + #Z) := by
    have h1 : ∀ z, |ind H z - ind P z| = ind (X ∪ Z) z := by
      intro z
      by_cases a : rep z ∈ X ∪ Z
      · rw [ind_of_mem (hXZH a), ind_of_notMem (fun h => (mem_sdiff.1 h).2 a), ind_of_mem a]; norm_num
      · rw [ind_of_notMem a]
        by_cases c : rep z ∈ H
        · rw [ind_of_mem c, ind_of_mem (mem_sdiff.2 ⟨c, a⟩)]; norm_num
        · rw [ind_of_notMem c, ind_of_notMem fun h => c (hPH h)]; norm_num
    simp only [h1]
    rw [sum_ind h2M fun h hh => hHrep h (hXZH hh), hXZc]; push_cast; ring
  have hZ1600 : (#Z : ℝ) ≤ 1600 * u := by
    have : #Z ≤ 1600 * u := by omega
    exact_mod_cast this
  have hclose' : ∑ z, |R z - ind P z| ≤ ρ * M := by
    calc _ ≤ ∑ z, (|R z - ind H z| + |ind H z - ind P z|) :=
          Finset.sum_le_sum fun z _ => abs_sub_le _ _ _
      _ ≤ ε * M + 2 * (u + #Z) := by rw [Finset.sum_add_distrib, hsumP]; linarith
      _ ≤ _ := by linarith
  have hI01 : ∀ z, ind P z = 0 ∨ ind P z = 1 := fun z => by
    by_cases h : rep z ∈ P
    · right; exact ind_of_mem h
    · left; exact ind_of_notMem h
  have hee : e * M = r ^ 8 * M / 20000 := by simp only [e]; ring
  have hfil : ∀ Q : Fin m → Prop, ∀ [DecidablePred Q],
      (#(J.filter Q) : ℝ) ≤ #(univ.filter Q) := fun Q _ => by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ J))
  have hJm : (#J : ℝ) = m - (#GR + b) := by
    have : #J + (#GR + b) = m := by omega
    have : (#J : ℝ) + (#GR + b) = m := by exact_mod_cast this
    linarith
  have hGRr : (#GR : ℝ) ≤ 400 * u := by exact_mod_cast hGR
  have hρη' : ρ * M ≤ η * M := mul_le_mul_of_nonneg_right hρη hM.le
  have S : Setting (ind P) R r e J A B :=
    { r0 := hr0, r1 := hr1, e0 := he
      e1 := by simp only [e]; linarith
      reg := hreg.mono hε4
      I01 := hI01
      Isymm := fun z => by
        by_cases h : rep z ∈ P
        · rw [ind_of_mem h, ind_of_mem (by rwa [rep_reflect])]
        · rw [ind_of_notMem h, ind_of_notMem (by rwa [rep_reflect])]
      close := by linarith
      Ane := hAne
      multA := fun g => ((hfil _).trans (hmA g)).trans p5
      multB := fun g => ((hfil _).trans (hmB g)).trans p5
      multAB := fun g => ((hfil _).trans (hmAB g)).trans p5
      avgA := fun z => by
        have h := avg_transfer (J := J) hreg.zero_one hI01 hr0.le hr1 z (havg z)
          (hclose'.trans hρη') hsmall
        have hbu' : 8 * (b : ℝ) ≤ u := by exact_mod_cast hbu
        have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
        rw [hee]
        refine h.trans ?_
        rw [hJm]; linarith
      Jle := by
        have h1 : #J ≤ M := by omega
        exact_mod_cast h1
      big := by linarith }
  obtain ⟨J', o, hJ'J, ho, hosame, hJ'c⟩ := halm M m (ind P) R e J A B S
    (by simp only [e]; linarith) (by
      rw [sum_ind h2M hPrep, hPc, hJc]; push_cast; ring) m2 hmM
    fun g => ((hfil _).trans (hmA g)).trans p4
  -- the slots left empty
  let used := J'.biUnion fun i => cells (A i) (B i) (o i)
  have hcov0 : Cov A B J' used := by
    refine ⟨o, fun i hi => ?_, fun i hi j hj hij => ?_, rfl⟩
    · have h1 := (mem_opts.1 (ho i hi)).2
      rw [cells, Finset.card_image_of_injective _ fun k l h => by
        by_contra hkl; exact h1 k l hkl (rep_eq_iff.1 h)]
      simp
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨k, _, rfl⟩ := mem_image.1 hv
      obtain ⟨l, _, hl⟩ := mem_image.1 hv'
      exact hosame i hi j hj hij k l (rep_eq_iff.1 hl.symm)
  have husedP : used ⊆ P := by
    refine Finset.biUnion_subset.2 fun i hi v hv => ?_
    obtain ⟨k, _, rfl⟩ := mem_image.1 hv
    exact ind_eq_one.1 ((mem_opts.1 (ho i hi)).1 k)
  have hJ'le : #J' ≤ #J := Finset.card_le_card hJ'J
  obtain ⟨t, ht⟩ : ∃ t, #J = #J' + t := ⟨#J - #J', by omega⟩
  have ht1 : 100 * (t : ℝ) ≤ β * M := by
    have : (#J : ℝ) = #J' + t := by exact_mod_cast ht
    linarith
  have h4t : 4 * t ≤ b := by
    have : 4 * (t : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hUn : #(P \ used) = 4 * t := by
    rw [Finset.card_sdiff_of_subset husedP, hcov0.card, hPc]; omega
  have hUnr : (#(P \ used) : ℝ) = 4 * t := by exact_mod_cast hUn
  let L := ((univ : Finset (Fin m)) \ GR) \ J'
  have hJ'GR : J' ⊆ univ \ GR := hJ'J.trans hJ
  have hLc : #L = b + t := by
    simp only [L]
    rw [Finset.card_sdiff_of_subset hJ'GR, Finset.card_sdiff_of_subset (subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hLr : (#L : ℝ) = b + t := by exact_mod_cast hLc
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  obtain ⟨L1, hL1, hL1c, X1, hX1, hX1c, hcov1⟩ := V.fill htrip (P \ used) (fun v hv => by
      have h1 := mem_sdiff.1 (mem_sdiff.1 hv).1
      exact mem_sdiff.2 ⟨h1.1, fun h => h1.2 (mem_union_left _ h)⟩) L
    (by rw [hUnr, hβ]; linarith) (by rw [hUnr, hLr]; linarith)
  have hL2c : #(L \ L1) = b - 3 * t := by
    rw [Finset.card_sdiff_of_subset hL1, hLc, hL1c, hUn]; omega
  have hL2r : (#(L \ L1) : ℝ) ≤ b := by
    have : #(L \ L1) ≤ b := by omega
    exact_mod_cast this
  have hX1r : (#X1 : ℝ) = 12 * t := by
    have : #X1 = 12 * t := by omega
    exact_mod_cast this
  obtain ⟨X2, hX2, hX2c, hcov2⟩ := V.fill_inside hXH htrip X1 (L \ L1)
    (by rw [hX1r, hβ]; linarith) (by
      have h1 : 4 * b + 1 < u := by
        have : 4 * (b : ℝ) + 1 < u := by linarith
        exact_mod_cast this
      omega)
  have hX2X : X2 ⊆ X := hX2.trans sdiff_subset
  have hX12 : Disjoint X1 X2 := Finset.disjoint_sdiff.mono_right hX2
  have hcov3 := hres (X \ (X1 ∪ X2)) sdiff_subset (by
    rw [Finset.card_sdiff_of_subset (union_subset hX1 hX2X), Finset.card_union_of_disjoint hX12]
    omega)
  exact assemble hXH hZ husedP hJ'GR hL1 hX1 hX2X hX12 hcov0 hcov1 hcov2 hcov3

end CubeTiling
