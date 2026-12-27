import LeanProofs.CubeTiling.Stages

/-!
# Proposition 10.2
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

theorem Inv.start {ι W : Type} [Fintype ι] [Fintype W] {N : ℕ} [NeZero N] {c : W → ι → ℤ}
    {s : W × W → ℤ} {CG : Finset (W × W)} {A A' : Finset ι} {J : ℕ} {χ : ZMod N → Hue J} {j : ℕ}
    {u z u' z' : ℝ} {t : ι → ZMod N} (h : Inv N c s CG A χ j u z t) (hA : A = A') (hu : u ≤ u')
    (hz : z ≤ z') : Inv N c s CG A' χ j u' z' t := by
  subst hA; exact ⟨h.st, h.free, h.later, h.fall.trans hu, h.col.trans hz⟩

/-- The number of cells placed by the batch `j`. -/
def nb {ι W : Type} [Fintype ι] [Fintype W] (c : W → ι → ℤ) (E Cp : List ι) (b : ℕ → Finset ι)
    (j : ℕ) : ℕ := #(placed c (upTo E Cp b (j + 1)) \ placed c (upTo E Cp b j))

theorem sum_nb {ι W : Type} [Fintype ι] [Fintype W] (c : W → ι → ℤ) (E Cp : List ι)
    (b : ℕ → Finset ι) (J : ℕ) :
    ∑ j ∈ range J, nb c E Cp b j + #(placed c (upTo E Cp b 0)) = #(placed c (upTo E Cp b J)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have := Finset.card_sdiff_add_card_eq_card (placed_mono c (B := upTo E Cp b (J + 1))
      (A := upTo E Cp b J) (by rw [upTo_succ]; exact subset_union_left))
    rw [Finset.sum_range_succ]
    unfold nb at *
    omega

theorem outside_labels (J K0 K1 : ℕ) (hK : 1 ≤ K0) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ β > (0 : ℝ), ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ {ι W : Type} [Fintype ι] [Fintype W]
      (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W)) (E Cp : List ι) (b : ℕ → Finset ι)
      (χ : ZMod N → Hue J), Orderly N c s CG E Cp b J K0 K1 θ β →
      Spread (cls χ (Sum.inr 0)) θ (2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) ⌊log N⌋₊ →
      Spread (cls χ (Sum.inr 1)) θ (2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) ⌊log N⌋₊ →
      (∀ j : Fin J, (nb c E Cp b j : ℝ) / N + θ / J ≤ 1 ∧
        Spread (cls χ (Sum.inl j)) ((nb c E Cp b j : ℝ) / N + θ / J)
          (2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) ⌊log N⌋₊) →
      #(placed c (upTo E Cp b 0)) ≤ 2 * θ * N ∧
      ∃ t : ι → ZMod N, Function.Injective (fun w => val t (c w)) ∧
        ∀ w, χ (val t (c w)) ≠ Sum.inr 2 := by
  have hK' : (1 : ℝ) ≤ K0 := by exact_mod_cast hK
  obtain ⟨ξ, hξ, hξ1, hξ2⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ θ ∧ 6 * K0 * ((1 + J * K0) * ξ) ≤ θ ^ K0 / 4 := by
    refine ⟨min θ (θ ^ K0 / 4 / (6 * K0 * (1 + J * K0))), by positivity, min_le_left _ _, ?_⟩
    have h := min_le_right θ (θ ^ K0 / 4 / (6 * K0 * (1 + J * K0)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨α0, hα0, hα0'⟩ : ∃ α0 : ℝ, 0 < α0 ∧ ∀ j : Fin J, α0 ≤ θ / J := by
    refine ⟨θ / (J + 1), by positivity, fun j => ?_⟩
    have : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_le _).trans_lt j.2
    gcongr; linarith
  obtain ⟨ω, hω, β, hβ, C, hC, N1, H⟩ := batch_full K0 K1 hK hα0 hθ hθ1 hξ
  obtain ⟨N2, hnum⟩ := outside_num K0 K1 J (θ := θ) (C := C) hθ hξ hω hβ
  refine ⟨β / 2, by positivity, max N1 N2, ?_⟩
  intro N _ hN ι W _ _ c s CG E Cp b χ O hE hF hb
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := hnum N ((le_max_right _ _).trans hN)
  have hNp : (0 : ℝ) < N := by exact_mod_cast n0
  have hL : 2 * K0 ≤ ⌊log N⌋₊ := Nat.le_floor (by push_cast; exact n3)
  have hA0 : upTo E Cp b 0 = E.toFinset ∪ Cp.toFinset := by simp [upTo]
  refine ⟨?_, ?_⟩
  · rw [hA0]
    have h1 := O.copied_few
    have h2 := O.few
    have h3 : ξ * N ≤ θ * N := by gcongr
    linarith
  let z0 : ℝ := β / 2 * N ^ 2 + 48 * (K0 ^ 2 * N ^ 2) / (N : ℝ) ^ (15 / 16 : ℝ)
  have key : ∀ j ≤ J, ∃ t, Inv N c s CG (upTo E Cp b j) χ j ((1 + j * K0) * ξ * N)
      (z0 + j * (C * N)) t := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨t, ht⟩ := first_stages O hθ hθ1 hE hF n2 n3 n4 n5
      exact ⟨t, ht.start rfl (by simp) (by simp [z0])⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, I⟩ := ih (by omega)
      have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
      obtain ⟨hα1, hQ⟩ := hb ⟨j, hj⟩
      simp only at hα1 hQ
      have hnb0 : (0 : ℝ) ≤ nb c E Cp b j / N := by positivity
      have hu : 6 * K0 * ((1 + j * K0) * ξ + K0 * ξ) ≤ θ ^ K0 / 4 := by
        refine le_trans ?_ hξ2
        have : (1 + j * K0) * ξ + K0 * ξ = (1 + (j + 1) * K0) * ξ := by ring
        rw [this]; gcongr
      have hcoll : (#(coll (dd c s CG) (upTo E Cp b j) t) : ℝ) ≤ β * N ^ 2 := by
        refine I.col.trans (le_trans ?_ n6)
        simp only [z0]; gcongr; linarith
      obtain ⟨t', h1, h2, h3, h4, h5⟩ := H N ((le_max_left _ _).trans hN) c s CG (upTo E Cp b j) (b j) t
        (cls χ (Sum.inl ⟨j, hj⟩)) (cls χ (Sum.inr 1)) (nb c E Cp b j / N + θ / J) ((1 + j * K0) * ξ)
        hu O.coef O.sgn O.cgs (O.batch j hj) (O.late j hj) I.st
        ((hα0' ⟨j, hj⟩).trans (by linarith)) hα1 (hQ.mono n1 hL) (hF.mono n1 hL)
        (Finset.disjoint_left.2 fun z g1 g2 => by
          have := (mem_cls.1 g1).symm.trans (mem_cls.1 g2); simp at this)
        (fun w hw h => I.later w hw ⟨j, hj⟩ le_rfl (mem_cls.1 h)) I.fall (by
          rw [← upTo_succ]
          change (nb c E Cp b j : ℝ) ≤ _
          have : 0 ≤ θ / J * N := by positivity
          have e : (nb c E Cp b j : ℝ) / N * N = nb c E Cp b j := by field_simp
          rw [add_mul, e]; linarith)
        (O.few_eq.trans (by gcongr; linarith)) hcoll
      rw [← upTo_succ] at h1 h3 h4 h5
      have hloc : ∀ w, In (upTo E Cp b (j + 1)) (c w) →
          (In (upTo E Cp b j) (c w) ∧ val t' (c w) = val t (c w)) ∨
            χ (val t' (c w)) = Sum.inl ⟨j, hj⟩ ∨ χ (val t' (c w)) = Sum.inr 1 := by
        intro w hw
        by_cases h : In (upTo E Cp b j) (c w)
        · exact Or.inl ⟨h, val_congr fun i hi => h2 i (by_contra fun h' => hi (h i h'))⟩
        · exact Or.inr ((h3 w hw h).imp mem_cls.1 mem_cls.1)
      refine ⟨t', h1, fun w hw => ?_, fun w hw i hi => ?_, h4.trans (le_of_eq ?_), h5.trans ?_⟩
      · rcases hloc w hw with ⟨g1, g2⟩ | g | g
        · rw [g2]; exact I.free w g1
        · rw [g]; simp
        · rw [g]; simp
      · rcases hloc w hw with ⟨g1, g2⟩ | g | g
        · rw [g2]; exact I.later w g1 i (by omega)
        · rw [g]; intro h
          have := congrArg Fin.val (Sum.inl.inj h); simp only at this; omega
        · rw [g]; simp
      · push_cast; ring
      · have := I.col; push_cast; linarith
  obtain ⟨t, I⟩ := key J le_rfl
  rw [O.all] at I
  have hall : ∀ f : ι → ℤ, In univ f := fun f i hi => absurd (mem_univ i) hi
  exact ⟨t, fun w w' h => by_contra fun hne => I.st.inj w w' hne (hall _) h, fun w => I.free w (hall _)⟩

/-- **Proposition 10.2.** -/
theorem outside (J K0 K1 : ℕ) (hJ : 0 < J) (hK : 1 ≤ K0) {θ r ε : ℝ} (hθ : 0 < θ) (hθr : 5 * θ ≤ r)
    (hr1 : r ≤ 1) (hθε : 50 * θ ≤ ε) :
    ∃ β > (0 : ℝ), ∃ N0 : ℕ, ∀ (N m : ℕ) [NeZero N], N0 ≤ N → |4 * (m : ℝ) - r * N| ≤ θ * N →
      ∀ {ι W : Type} [Fintype ι] [Fintype W]
      (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W)) (E Cp : List ι) (b : ℕ → Finset ι),
      Orderly N c s CG E Cp b J K0 K1 θ β → Fintype.card W + 4 * m = N →
      ∃ t : ι → ZMod N, Function.Injective (fun w => val t (c w)) ∧ ∃ R : ZMod (2 * N) → ℝ,
        Reg R r ε ∧ #(unused (univ.image fun w => val t (c w))) = 4 * m ∧
        ∑ z, |R z - ind (unused (univ.image fun w => val t (c w))) z| ≤ ε * (2 * N : ℕ) := by
  have hθ1 : θ ≤ 1 := by linarith
  obtain ⟨β, hβ, N1, H⟩ := outside_labels J K0 K1 hK hθ hθ1
  obtain ⟨N2, hpal⟩ := palette (κ := Hue J) hθ
  obtain ⟨N3, hnum⟩ := outside_num K0 K1 J (θ := θ) (C := 1) hθ one_pos hθ one_pos
  refine ⟨β, hβ, max N1 (max N2 (max N3 3)), ?_⟩
  intro N m _ hN hm ι W _ _ c s CG E Cp b O hW
  simp only [max_le_iff] at hN
  obtain ⟨n0, n1, -⟩ := hnum N hN.2.2.1
  have hNp : (0 : ℝ) < N := by exact_mod_cast n0
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨hm1, hm2⟩ := abs_le.1 hm
  have hsum := sum_nb c E Cp b J
  rw [O.all, show placed c univ = univ from Finset.filter_true_of_mem fun w _ i hi =>
    absurd (mem_univ i) hi, Finset.card_univ] at hsum
  let n₀ := #(placed c (upTo E Cp b 0))
  have hsum' : ∑ j : Fin J, (nb c E Cp b j : ℝ) + n₀ + 4 * m = N := by
    have : ∑ j : Fin J, nb c E Cp b j + n₀ + 4 * m = N := by
      rw [Fin.sum_univ_eq_sum_range (fun j => nb c E Cp b j)]; omega
    exact_mod_cast this
  let f : ℝ := (4 * m + n₀) / N - 3 * θ
  have hn₀ : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hf0 : 0 ≤ f := by
    simp only [f]; rw [sub_nonneg, le_div_iff₀ hNp]; nlinarith
  let p : Law (Hue J) :=
    { mass := Sum.elim (fun j => (nb c E Cp b j : ℝ) / N + θ / J) ![θ, θ, f]
      pos := by
        rintro (j | j)
        · simp only [Sum.elim_inl]; positivity
        · fin_cases j <;> simp [hθ.le, hf0]
      total := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
        have e1 : ∑ j : Fin J, (nb c E Cp b j : ℝ) = N - n₀ - 4 * m := by linarith
        rw [e1]
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp; ring }
  have hle1 : ∀ k, p.mass k ≤ 1 := fun k => by
    rw [← p.total]; exact Finset.single_le_sum (fun i _ => p.pos i) (mem_univ k)
  obtain ⟨χ, h1, h2⟩ := hpal N hN.2.1 p (Sum.inr 2)
  obtain ⟨h3, t, ht, hfree⟩ := H N hN.1 c s CG E Cp b χ O (h1 (Sum.inr 0)) (h1 (Sum.inr 1))
    fun j => ⟨hle1 (Sum.inl j), h1 (Sum.inl j)⟩
  have hf : p.mass (Sum.inr 2) = f := rfl
  rw [hf] at h2
  have hUc : #(univ.image fun w => val t (c w)) = Fintype.card W := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ]
  have hu := unused_card (univ.image fun w => val t (c w))
  refine ⟨t, ht, _, h2.change (by linarith) hr1 hf0 (hle1 (Sum.inr 2)) ?_, by omega, ?_⟩
  · have e : |f - r| ≤ 4 * θ := by
      have h3' : (n₀ : ℝ) ≤ 2 * θ * N := h3
      simp only [f]
      rw [abs_le]
      constructor
      · have : r - θ ≤ (4 * m + n₀) / N := by rw [le_div_iff₀ hNp]; nlinarith
        linarith
      · have : (4 * m + n₀) / N ≤ r + 3 * θ := by rw [div_le_iff₀ hNp]; nlinarith
        linarith
    linarith
  · refine (unused_close (Finset.disjoint_left.2 fun z hz hz' => ?_)).trans ?_
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hz'
      exact hfree w (mem_cls.1 hz)
    · rw [hUc]
      have g1 := h1 (Sum.inr 2) {(7, 0)} (by
        rw [Finset.card_singleton]
        refine Nat.le_floor ?_
        rw [Nat.cast_one, Real.le_log_iff_exp_le hNp]
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN.2.2.2
        linarith [Real.exp_one_lt_three])
        (fun a ha => by
          have : slope 7 ≠ 0 := by decide
          rw [Finset.mem_singleton.1 ha]; exact this)
      have g2 : (univ.filter fun z => ∀ a ∈ ({(7, 0)} : Finset (Fin 13 × ZMod N)),
          ev a z ∈ cls χ (Sum.inr 2)) = cls χ (Sum.inr 2) := by
        ext z
        have : slope 7 = 1 := by decide
        simp [ev, this]
      rw [g2, Finset.card_singleton, pow_one, hf] at g1
      have g3 := (abs_le.1 g1).1
      have g4 : f * N = 4 * m + n₀ - 3 * θ * N := by simp only [f]; field_simp
      have g5 : 2 * (N : ℝ) ^ (-(1 / 8) : ℝ) * N ≤ θ * N := by gcongr
      have g6 : (Fintype.card W : ℝ) + 4 * m = N := by exact_mod_cast hW
      push_cast
      have : 50 * θ * N ≤ ε * N := by gcongr
      nlinarith
end CubeTiling
