import LeanProofs.CubeTiling.TreeSide

/-!
# Almost every tree is typical: the union bound
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] [Nonempty V] {opp : V → V}

theorem geom_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (M : ℕ) : ∑ g ∈ Icc 1 M, x ^ g ≤ 2 * x := by
  have : Icc 1 M = Ico 1 (M + 1) := by ext; simp
  rw [this]
  refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
  rw [pow_one, div_le_iff₀ (by linarith)]
  nlinarith

/-- Subtrees of all sizes. -/
theorem pr_all_big (hopp : IsPairing opp) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {B : ℕ} (hB : 200 / θ ≤ B) :
    Pr opp (fun q _ => ¬ ∀ g, 1 ≤ g → (big q ((B ^ 2) ^ g) : ℝ) ≤ (θ / 100) ^ g * Fintype.card V) ≤
      4000 / (θ * B) := by
  set N := Fintype.card V with hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hBp : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hB1 : (200 : ℝ) ≤ B := le_trans (by rw [le_div_iff₀ h0]; linarith) hB
  have hB2 : 2 ≤ B := by exact_mod_cast (show (2 : ℝ) ≤ B by linarith)
  set x := 100 / (θ * B) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [div_le_iff₀ h0] at hB
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let T := (Icc 1 N).filter fun g => (B ^ 2) ^ g ≤ N
  refine le_trans (Pr_mono hopp (B := fun q μ => ∃ g ∈ T, (θ / 100) ^ g * N < big q ((B ^ 2) ^ g))
    fun q o μ _ _ h => ?_) ((Pr_exists hopp T _).trans ?_)
  · push Not at h
    obtain ⟨g, hg, h⟩ := h
    have h3 : (B ^ 2) ^ g ≤ N := by
      by_contra hcon
      have : big q ((B ^ 2) ^ g) = 0 := by
        rw [big, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ h'
        exact hcon (h'.trans (Finset.card_le_univ _))
      rw [this, Nat.cast_zero] at h
      exact absurd h (not_lt.2 (by positivity))
    have h4 : g ≤ N := by
      refine le_trans ?_ h3
      calc g ≤ 2 ^ g := (Nat.lt_two_pow_self).le
        _ ≤ (B ^ 2) ^ g := Nat.pow_le_pow_left (by nlinarith) _
    exact ⟨g, mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hg, h4⟩, h3⟩, h⟩
  · calc _ ≤ ∑ g ∈ T, 20 * x ^ g := by
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨-, h3⟩ := mem_filter.1 hg
          refine (pr_big hopp (Nat.one_le_pow _ _ (by positivity)) h3 (by positivity)).trans (le_of_eq ?_)
          have : √(((B ^ 2) ^ g : ℕ) : ℝ) = (B : ℝ) ^ g := by
            push_cast
            rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
          rw [this, hx, div_pow, div_pow, mul_pow, ← hN]
          field_simp
      _ ≤ ∑ g ∈ Icc 1 N, 20 * x ^ g :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 20 * (2 * x) := by rw [← Finset.mul_sum]; gcongr; exact geom_small hx0 hx1 N
      _ = _ := by rw [hx]; ring

/-- Clusters of all sizes. -/
theorem pr_all_bad (hopp : IsPairing opp) {K d M : ℕ} (hM : 4 * M < Fintype.card V) {s τ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : 2 * (d : ℝ) ≤ s ^ 2 * Fintype.card V) (hτ : 0 < τ)
    (hsτ : 12 * s ≤ τ) :
    Pr opp (fun q μ => (∀ v, #(skel q K) + dep q v ≤ d) ∧
      ¬ ∀ k, 1 ≤ k → k ≤ M → (bad q (fl q (skel q K) μ) (k + 1) : ℝ) ≤ τ ^ k * Fintype.card V) ≤
      36 * s / τ := by
  have hNp : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have he : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set x := 6 * s / τ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_div_iff₀ hτ (by norm_num)]; linarith
  refine le_trans (Pr_mono hopp (B := fun q μ => ∃ k ∈ Icc 1 M, (∀ v, #(skel q K) + dep q v ≤ d) ∧
    τ ^ k * Fintype.card V < bad q (fl q (skel q K) μ) (k + 1)) fun q o μ _ _ h => ?_)
    ((Pr_exists hopp _ _).trans ?_)
  · obtain ⟨h2, h3⟩ := h
    push Not at h3
    obtain ⟨k, k1, k2, k3⟩ := h3
    exact ⟨k, Finset.mem_Icc.2 ⟨k1, k2⟩, h2, k3⟩
  · calc _ ≤ ∑ k ∈ Icc 1 M, 3 * x ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := (Finset.mem_Icc.1 hk).2
          refine (pr_bad hopp (by omega) hs0 hs1 hs (by positivity)).trans ?_
          calc _ = exp 1 ^ (k + 1) * (2 * s) ^ k / τ ^ k := by field_simp
            _ ≤ 3 ^ (k + 1) * (2 * s) ^ k / τ ^ k := by gcongr
            _ = _ := by
                have : (6 * s) ^ k = 3 ^ k * (2 * s) ^ k := by rw [← mul_pow]; congr 1; ring
                rw [hx, div_pow, this, pow_succ]; ring
      _ ≤ 3 * (2 * x) := by rw [← Finset.mul_sum]; gcongr; exact geom_small hx0 hx1 M
      _ = _ := by rw [hx]; ring

set_option maxHeartbeats 1000000 in
/-- **Almost every tree is typical.** -/
theorem tree_side {θ δ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ K : ℕ, 1 ≤ K ∧
    ∀ β > (0 : ℝ), ∃ N0 : ℕ, ∀ N ≥ N0, ∀ {V : Type} [Fintype V] [Nonempty V] {opp : V → V},
      Fintype.card V = N → IsPairing opp → Pr opp (fun q μ => ¬ TreeGood N K θ β q μ) ≤ 9 * δ := by
  -- constants
  obtain ⟨B, hB⟩ := exists_nat_ge (4000 / (θ * δ))
  have hBp : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hBθ : 200 / θ ≤ B := by
    refine le_trans ?_ hB
    rw [div_le_div_iff₀ h0 (by positivity)]; nlinarith
  have hB1 : (1 : ℝ) ≤ B := le_trans (by rw [le_div_iff₀ h0]; linarith) hBθ
  have hBn : 1 ≤ B := by exact_mod_cast hB1
  obtain ⟨A, hA⟩ : ∃ A, A = B ^ 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_pow _ _ hBn
  have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  obtain ⟨y, hy⟩ : ∃ y, y = θ / (100 * A) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyθ : y ≤ θ / 100 := by rw [hy]; gcongr; linarith
  have hy1 : y ≤ 1 / 100 := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = y ^ 40 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκy : κ ≤ y := by
    calc κ ≤ y ^ 1 := by rw [hκ]; exact pow_le_pow_of_le_one hy0.le (by linarith) (by norm_num)
      _ = y := pow_one _
  have hκA : A * κ ≤ θ / 100 := by
    calc A * κ ≤ A * y := by gcongr
      _ = θ / 100 := by rw [hy]; field_simp
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = κ ^ 12 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact pow_le_one₀ hκ0.le (by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = -log τ := ⟨_, rfl⟩
  have hΛe : Λ = 480 * log (1 / y) := by
    rw [hΛ, hτ, hκ, Real.log_pow, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have hly : log (1 / θ) ≤ log (1 / y) := by
    refine Real.log_le_log (by positivity) (one_div_le_one_div_of_le hy0 (by linarith))
  have hly1 : 1 ≤ log (1 / y) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (100 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy0]; linarith
    linarith [Real.exp_one_lt_d9]
  have hτe : exp (-Λ) = τ := by rw [hΛ, neg_neg, Real.exp_log hτ0]
  obtain ⟨s, hs⟩ : ∃ s, s = τ * δ / 36 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = θ ^ 12 * s ^ 2 / 300 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσs : σ ≤ s ^ 2 / 300 := by
    rw [hσ]; gcongr; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0.le h1)
  have hτθ : 576 * τ ≤ θ ^ 12 := by
    have : κ ≤ θ / 100 := hκy.trans hyθ
    calc 576 * τ ≤ 576 * (θ / 100) ^ 12 := by rw [hτ]; gcongr
      _ ≤ _ := by rw [div_pow]; have : 0 < θ ^ 12 := by positivity
                  norm_num; linarith
  have hsσ : 144 * (σ + 2 * κ ^ 12) ≤ θ ^ 12 := by
    have : σ ≤ θ ^ 12 / 300 := by
      rw [hσ]; gcongr; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0.le hs1)
    rw [← hτ]; linarith
  obtain ⟨K, hK⟩ := exists_nat_ge ((20 / (σ * δ)) ^ 2)
  obtain ⟨k, hk⟩ : ∃ k, k = K + 1 := ⟨_, rfl⟩
  refine ⟨k, by omega, fun β hβ => ?_⟩
  have hKs : 20 / (σ * δ) ≤ √((k + 1 : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le (hK.trans ?_); rw [hk]; push_cast; linarith
  obtain ⟨C, hC⟩ := exists_nat_ge ((4 * (k : ℝ) ^ 2 + 2) / δ)
  have hCp' : (0 : ℝ) < C := lt_of_lt_of_le (by positivity) hC
  have hCp : 0 < C := by exact_mod_cast hCp'
  have hC2 : 2 / (C : ℝ) ≤ δ := by
    rw [div_le_iff₀ hδ] at hC; rw [div_le_iff₀ hCp']; nlinarith [sq_nonneg (k : ℝ)]
  have hC4 : 4 * (k : ℝ) ^ 2 / C ≤ δ := by
    rw [div_le_iff₀ hδ] at hC; rw [div_le_iff₀ hCp']; nlinarith [sq_nonneg (k : ℝ)]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 36 * k ^ 3 + 12 * k ^ 5 * (C + 1) + 6 * k ^ 4 * (C + 1) + 6 * k * C := ⟨_, rfl⟩
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (β / D) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hηβ : η * D ≤ β := by
    calc η * D ≤ β / D * D := by gcongr; exact hη ▸ min_le_right _ _
      _ = β := by field_simp
  -- large N
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((ev_msz (θ := θ) (Λ := Λ) h0 h1 (by linarith) (by linarith)).and
    ((ev_hgt (c := s ^ 2 / 8) (by positivity)).and ((ev_nat (8 / s ^ 2)).and ((ev_height hδ).and
    ((ev_three hδ).and ((ev_log (2 * k / δ)).and ((ev_nat (1 / η ^ 2)).and
    ((ev_hgt (c := η ^ 2) (by positivity)).and ((eventually_ge_atTop (k + 1)).and
    ((eventually_ge_atTop 12).and (ev_log 1)))))))))))
  refine ⟨N0, fun N hN V _ _ opp hV hopp => ?_⟩
  obtain ⟨⟨m1, m2, m3, m4⟩, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := hN0 N hN
  subst hV
  set N := Fintype.card V with hNV
  obtain ⟨M, hM⟩ : ∃ M, M = msz Λ N := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = hgt N := ⟨_, rfl⟩
  rw [← hM] at m1 m2 m3 m4
  rw [← hh] at n1 n3 n4 n7
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hhp : 0 < h := hh ▸ hgt_pos (by omega)
  obtain ⟨d, hd⟩ : ∃ d, d = ⌊s ^ 2 * N / 2⌋₊ := ⟨_, rfl⟩
  have hd1 : 2 * (d : ℝ) ≤ s ^ 2 * N := by
    have := Nat.floor_le (show 0 ≤ s ^ 2 * (N : ℝ) / 2 by positivity); rw [hd]; linarith
  have hd2 : σ * N + h ≤ d := by
    have a1 := Nat.lt_floor_add_one (s ^ 2 * (N : ℝ) / 2)
    rw [div_le_iff₀ (by positivity)] at n2
    have a2 : σ * N ≤ s ^ 2 / 300 * N := by gcongr
    rw [← hd] at a1
    linarith
  -- the bad events
  have p1 := pr_height hopp h
  have p2 := pr_big hopp (L := k + 1) (by omega) n8 (t := σ * N) (by positivity)
  have p3 := pr_all_big hopp h0 h1 hBθ
  have p4 := pr_all_bad hopp (K := k) (d := d) (M := M) m3 hs0.le hs1 hd1 hτ0 (by rw [hs]; nlinarith)
  have p5 := pr_sib hopp hCp
  have p6 := pr_copies hopp (by omega) hhp hCp
  have p7 := pr_cross hopp (K := k) (by omega) hhp hCp
  have p8 := pr_near hopp (K := k) (by omega) (t := log N) (by linarith)
  have p9 := pr_three hopp n9 h
  have q2 : 20 * (N : ℝ) / √((k + 1 : ℕ) : ℝ) / (σ * N) ≤ δ := by
    have : 0 < √((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)] at hKs
    rw [div_div, div_le_iff₀ (by positivity)]
    calc 20 * (N : ℝ) ≤ √((k + 1 : ℕ) : ℝ) * (σ * δ) * N := by gcongr
      _ = _ := by ring
  have q3 : 4000 / (θ * B) ≤ δ := by
    rw [div_le_iff₀ (by positivity)] at hB ⊢; linarith
  have q4 : 36 * s / τ ≤ δ := by rw [hs]; apply le_of_eq; field_simp
  have q8 : 2 * (k : ℝ) / log N ≤ δ := by
    rw [div_le_iff₀ hδ] at n5; rw [div_le_iff₀ (by linarith)]; linarith
  refine le_trans (Pr_mono hopp (B := fun q μ => (¬ ∀ v, dep q v ≤ h) ∨ (σ * N < big q (k + 1)) ∨
    (¬ ∀ g, 1 ≤ g → (big q ((B ^ 2) ^ g) : ℝ) ≤ (θ / 100) ^ g * N) ∨
    ((∀ v, #(skel q k) + dep q v ≤ d) ∧
      ¬ ∀ j, 1 ≤ j → j ≤ M → (bad q (fl q (skel q k) μ) (j + 1) : ℝ) ≤ τ ^ j * N) ∨
    (¬ sib q ≤ C * N) ∨ ((∀ v, dep q v ≤ h) ∧ ¬ nPart (above q) μ ≤ C * h) ∨
    ((∀ v, dep q v ≤ h) ∧ ¬ #(cross q μ (skel q k)) ≤ C * h) ∨
    (¬ (nPart (near q (skel q k)) μ : ℝ) ≤ log N) ∨ ((∀ v, dep q v ≤ h) ∧ ¬ NoThree q μ))
    fun q o μ H hμ hbad => ?_) ?_
  · by_contra hcon
    simp only [not_or, not_and, not_not, not_lt] at hcon
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcon
    refine hbad ⟨c9 c1, fun I _ ax o' H' hheads hcopy => ?_⟩
    have c2' : (#(skel q k) : ℝ) ≤ σ * N := c2
    have c4' := c4 fun v => by
      have : (#(skel q k) : ℝ) + dep q v ≤ d := by
        have : (dep q v : ℝ) ≤ h := by exact_mod_cast c1 v
        linarith
      exact_mod_cast this
    obtain ⟨t1, nc, B1, B2, B3, t2⟩ := typical_of (N := N) (K := k) (h := h) (C := C) (M := M) (A := A)
      (θ := θ) (κ := κ) (σ := σ) (β := β) (η := η) rfl H' ⟨c5, c1, c6 c1, c8, c7 c1⟩
      ⟨c2', by rw [hA]; exact c3, by rw [← hτ]; exact c4', by rw [← hτ, ← hτe]; exact m2⟩ hheads hcopy n8 (by simp [hM, msz]) hA1 h0 h1 hκ0 hκA hσ0.le
      hsσ m1 m4 hη0.le hη1 (by rw [← hD]; exact hηβ) (by rw [div_le_iff₀ (by positivity)] at n6; linarith) n7
    exact ⟨M, nc, B1, B2, B3, t1, t2⟩
  · refine (Pr_or hopp _ _).trans ?_
    refine (add_le_add p1 ((Pr_or hopp _ _).trans (add_le_add p2 ((Pr_or hopp _ _).trans (add_le_add p3
      ((Pr_or hopp _ _).trans (add_le_add p4 ((Pr_or hopp _ _).trans (add_le_add p5
      ((Pr_or hopp _ _).trans (add_le_add p6 ((Pr_or hopp _ _).trans (add_le_add p7
      ((Pr_or hopp _ _).trans (add_le_add p8 p9))))))))))))))).trans ?_
    linarith

end CubeTiling
