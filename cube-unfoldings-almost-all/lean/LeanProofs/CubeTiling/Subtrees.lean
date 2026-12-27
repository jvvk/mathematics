import LeanProofs.CubeTiling.Restrict

/-!
# Few vertices have many descendants
-/

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical Nat

theorem fact_lower (n : ℕ) (hn : 0 < n) : 2 * √n * ((n : ℝ) / exp 1) ^ n ≤ n ! := by
  refine le_trans ?_ (Stirling.le_factorial_stirling n)
  gcongr
  rw [show (2 : ℝ) * √n = √(4 * n) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  have := Real.pi_gt_three
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem fact_upper (n : ℕ) (hn : 0 < n) : (n ! : ℝ) ≤ exp 1 * √n * ((n : ℝ) / exp 1) ^ n := by
  have h1 := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, Nat.zero_add,
    Stirling.stirlingSeq_one] at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Stirling.stirlingSeq at h1
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num)]
  have : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The probability that a binomial variable equals its mean. -/
theorem binom_bound {N h : ℕ} (h1 : 1 ≤ h) (h2 : h < N) :
    (N.choose h : ℝ) * ((h : ℝ) ^ h * ((N - h : ℕ) : ℝ) ^ (N - h)) ≤
      (N : ℝ) ^ N * √(N / (h * (N - h : ℕ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h2
  have e : h + k + 1 - h = k + 1 := by omega
  rw [e]
  set j := k + 1 with hj
  have hN : h + k + 1 = h + j := by omega
  rw [hN]
  have hh : (0 : ℝ) < h := by exact_mod_cast h1
  have hjp : (0 : ℝ) < j := by positivity
  have hNp : (0 : ℝ) < ((h + j : ℕ) : ℝ) := by push_cast; positivity
  have a1 := fact_lower h h1
  have a2 := fact_lower j (by omega)
  have a3 := fact_upper (h + j) (by omega)
  have c := Nat.add_choose_mul_factorial_mul_factorial h j
  have c' : ((h + j).choose h : ℝ) * (h ! * j !) = ((h + j) ! : ℕ) := by
    rw [← mul_assoc, Nat.choose_symm_add]; exact_mod_cast c
  have hE : (0 : ℝ) < exp 1 := exp_pos 1
  have he4 : exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have key : ((h + j).choose h : ℝ) * ((2 * √h * ((h : ℝ) / exp 1) ^ h) * (2 * √j * ((j : ℝ) / exp 1) ^ j)) ≤
      exp 1 * √((h + j : ℕ) : ℝ) * (((h + j : ℕ) : ℝ) / exp 1) ^ (h + j) := by
    refine le_trans ?_ a3
    rw [← c']
    gcongr
  rw [Real.sqrt_div hNp.le, Real.sqrt_mul hh.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have key2 := mul_le_mul_of_nonneg_right key (show (0 : ℝ) ≤ exp 1 ^ (h + j) by positivity)
  have l1 : ((h + j).choose h : ℝ) * ((2 * √h * ((h : ℝ) / exp 1) ^ h) * (2 * √j * ((j : ℝ) / exp 1) ^ j)) *
      exp 1 ^ (h + j) = 4 * (((h + j).choose h : ℝ) * ((h : ℝ) ^ h * (j : ℝ) ^ j) * (√h * √j)) := by
    rw [div_pow, div_pow, pow_add]; field_simp; ring
  have l2 : exp 1 * √((h + j : ℕ) : ℝ) * (((h + j : ℕ) : ℝ) / exp 1) ^ (h + j) * exp 1 ^ (h + j) =
      exp 1 * (((h + j : ℕ) : ℝ) ^ (h + j) * √((h + j : ℕ) : ℝ)) := by
    rw [div_pow]; field_simp
  rw [l1, l2] at key2
  have : exp 1 * (((h + j : ℕ) : ℝ) ^ (h + j) * √((h + j : ℕ) : ℝ)) ≤
      4 * (((h + j : ℕ) : ℝ) ^ (h + j) * √((h + j : ℕ) : ℝ)) := by gcongr
  linarith

theorem tele1 (h : ℕ) (h1 : 1 ≤ h) : 1 / ((h : ℝ) * √h) ≤ 4 * (1 / √h - 1 / √(h + 1 : ℕ)) := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast h1
  set a := √(h : ℝ) with ha
  set b := √((h + 1 : ℕ) : ℝ) with hb
  have ha2 : a ^ 2 = h := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = h + 1 := by rw [hb, Real.sq_sqrt (by positivity)]; push_cast; ring
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_sqrt.2 hh
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hb15 : b ≤ 3 / 2 * a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  rw [← ha2]
  have h3 : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    have : b ≠ 0 := by positivity
    have : a ≠ 0 := by positivity
    have : a + b ≠ 0 := by positivity
    field_simp
    nlinarith
  rw [h3, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : a * b * (a + b) ≤ a * (3 / 2 * a) * (a + 3 / 2 * a) := by gcongr
  nlinarith [pow_pos (by linarith : 0 < a) 3]

theorem sum1 {L M : ℕ} (hL : 1 ≤ L) (hM : L ≤ M) : ∑ h ∈ Ico L M, 1 / ((h : ℝ) * √h) ≤ 4 / √L := by
  have : ∑ h ∈ Ico L M, 1 / ((h : ℝ) * √h) ≤ 4 * (1 / √L - 1 / √M) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM]
      have := tele1 M (hL.trans hM)
      linarith
  refine this.trans ?_
  have : 0 ≤ 1 / √(M : ℝ) := by positivity
  rw [show 4 / √(L : ℝ) = 4 * (1 / √L) by ring]
  linarith

theorem sum2 (M : ℕ) : ∑ k ∈ range M, 1 / √((k + 1 : ℕ) : ℝ) ≤ 2 * √M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    set a := √(M : ℝ)
    set b := √((M + 1 : ℕ) : ℝ) with hb
    have ha2 : a ^ 2 = M := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = M + 1 := by rw [hb, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hbp : 0 < b := by positivity
    have : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hbp]; nlinarith [sq_nonneg (b - a)]
    linarith

/-- **Few vertices have many descendants.** -/
theorem large_moment {V : Type} [Fintype V] {L : ℕ} (hL : 1 ≤ L) (hLN : L ≤ Fintype.card V) :
    ∑ q ∈ rootedTrees V, (#(univ.filter fun v => L ≤ #(desc q v)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * (20 * Fintype.card V / √L) := by
  set N := Fintype.card V with hN
  have hNpos : 0 < N := hL.trans hLN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
  haveI : Nonempty V := Fintype.card_pos_iff.1 (hN ▸ hNpos)
  have hsq : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hNp.le
  -- one size
  have hone : ∀ h ∈ Ico L N, ((∑ q ∈ rootedTrees V, #(univ.filter fun v => #(desc q v) = h) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (N - 1) * (2 * N * (1 / ((h : ℝ) * √h)) + 4 * (1 / √((N - h : ℕ) : ℝ))) := by
    intro h hh
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 hh
    have a0 : 1 ≤ h := hL.trans a1
    have hhp : (0 : ℝ) < h := by exact_mod_cast a0
    have hkp : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt a2
    have hsum : (h : ℝ) + ((N - h : ℕ) : ℝ) = N := by rw [Nat.cast_sub a2.le]; ring
    refine (Nat.cast_le.2 (subtree_count a0 a2)).trans ?_
    push_cast
    have b1 := binom_bound a0 a2
    have b2 : (N.choose h : ℝ) * ((h : ℝ) ^ (h - 1) * ((N - h : ℕ) : ℝ) ^ (N - h)) ≤
        (N : ℝ) ^ (N - 1) * (N / h * √(N / (h * (N - h : ℕ)))) := by
      have p1 : (h : ℝ) ^ h = h ^ (h - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel a0]
      have p2 : (N : ℝ) ^ N = N ^ (N - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hNpos]
      rw [p1, p2] at b1
      rw [show (N : ℝ) ^ (N - 1) * (N / h * √(N / (h * (N - h : ℕ)))) =
        (N : ℝ) ^ (N - 1) * N * √(N / (h * (N - h : ℕ))) / h by ring, le_div_iff₀ hhp]
      linarith
    refine b2.trans ?_
    gcongr
    have sh : 0 < √(h : ℝ) := by positivity
    have sk : 0 < √((N - h : ℕ) : ℝ) := by positivity
    rcases le_total (2 * h) N with c | c
    · -- small subtree
      have c1 : (N : ℝ) / (h * (N - h : ℕ)) ≤ 4 / h := by
        have : (2 * h : ℝ) ≤ N := by exact_mod_cast c
        rw [div_le_div_iff₀ (by positivity) hhp]
        nlinarith
      have c2 : √((N : ℝ) / (h * (N - h : ℕ))) ≤ 2 / √h := by
        refine (Real.sqrt_le_sqrt c1).trans (le_of_eq ?_)
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc _ ≤ N / h * (2 / √h) := by gcongr
        _ = 2 * N * (1 / ((h : ℝ) * √h)) := by field_simp
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have c0 : (N : ℝ) ≤ 2 * h := by exact_mod_cast c
      have c1 : (N : ℝ) / (h * (N - h : ℕ)) ≤ 4 / (N - h : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) hkp]; nlinarith
      have c2 : √((N : ℝ) / (h * (N - h : ℕ))) ≤ 2 / √((N - h : ℕ) : ℝ) := by
        refine (Real.sqrt_le_sqrt c1).trans (le_of_eq ?_)
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have c3 : (N : ℝ) / h ≤ 2 := by rw [div_le_iff₀ hhp]; exact c0
      calc _ ≤ 2 * (2 / √((N - h : ℕ) : ℝ)) := by gcongr
        _ = 4 * (1 / √((N - h : ℕ) : ℝ)) := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  -- the root
  have hroot : ∀ q ∈ rootedTrees V, #(univ.filter fun v => #(desc q v) = N) ≤ 1 := by
    intro q hq
    obtain ⟨o, H⟩ := mem_rooted.1 hq
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    have t : ∀ a, #(desc q a) = N → a = o := fun a ha => by
      have : desc q a = univ := Finset.card_eq_iff_eq_univ _ |>.1 ha
      exact le_of_none H.root (mem_desc.1 (this ▸ mem_univ o))
    rw [t a (mem_filter.1 ha).2, t b (mem_filter.1 hb).2]
  have hsplit : ∀ q ∈ rootedTrees V, #(univ.filter fun v => L ≤ #(desc q v)) ≤
      ∑ h ∈ Ico L N, #(univ.filter fun v => #(desc q v) = h) + 1 := by
    intro q hq
    have : (univ.filter fun v => L ≤ #(desc q v)) ⊆
        ((Ico L N).biUnion fun h => univ.filter fun v => #(desc q v) = h) ∪
          univ.filter fun v => #(desc q v) = N := by
      intro v hv
      have h1 := (mem_filter.1 hv).2
      have h2 : #(desc q v) ≤ N := Finset.card_le_univ _
      rcases h2.lt_or_eq with h3 | h3
      · exact mem_union_left _ (mem_biUnion.2 ⟨_, Finset.mem_Ico.2 ⟨h1, h3⟩, by simp⟩)
      · exact mem_union_right _ (by simp [h3])
    exact (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_biUnion_le (hroot q hq)))
  have hcardT : (#(rootedTrees V) : ℝ) = (N : ℝ) ^ (N - 1) := by rw [card_rooted]; push_cast; rfl
  calc _ ≤ ∑ q ∈ rootedTrees V, ((∑ h ∈ Ico L N, #(univ.filter fun v => #(desc q v) = h) + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun q hq => by exact_mod_cast hsplit q hq
    _ = ∑ h ∈ Ico L N, ((∑ q ∈ rootedTrees V, #(univ.filter fun v => #(desc q v) = h) : ℕ) : ℝ) +
          (N : ℝ) ^ (N - 1) := by
        push_cast
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, mul_one, hcardT]
    _ ≤ ∑ h ∈ Ico L N, (N : ℝ) ^ (N - 1) * (2 * N * (1 / ((h : ℝ) * √h)) + 4 * (1 / √((N - h : ℕ) : ℝ))) +
          (N : ℝ) ^ (N - 1) := by gcongr with h hh; exact hone h hh
    _ = (N : ℝ) ^ (N - 1) * (2 * N * ∑ h ∈ Ico L N, 1 / ((h : ℝ) * √h) +
          4 * ∑ h ∈ Ico L N, 1 / √((N - h : ℕ) : ℝ) + 1) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ _ := by
        gcongr
        have s1 := sum1 hL hLN
        have s2 : ∑ h ∈ Ico L N, 1 / √((N - h : ℕ) : ℝ) ≤ 2 * √N := by
          refine le_trans ?_ (sum2 N)
          have : ∑ h ∈ Ico L N, 1 / √((N - h : ℕ) : ℝ) ≤ ∑ h ∈ range N, 1 / √((N - h : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => mem_range.2 (Finset.mem_Ico.1 hh).2)
              fun _ _ _ => by positivity
          refine this.trans (le_of_eq ?_)
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun h hh => ?_
          have := mem_range.1 hh
          rw [show N - (N - 1 - h) = h + 1 by omega]
        have hLp : (0 : ℝ) < √L := Real.sqrt_pos.2 (by exact_mod_cast hL)
        have s3 : √(N : ℝ) ≤ N / √L := by
          rw [le_div_iff₀ hLp]
          calc √(N : ℝ) * √L ≤ √N * √N := by gcongr
            _ = N := by rw [← pow_two, hsq]
        have s4 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast hNpos)
        calc _ ≤ 2 * N * (4 / √L) + 4 * (2 * √N) + √N := by gcongr
          _ ≤ 2 * N * (4 / √L) + 4 * (2 * (N / √L)) + N / √L := by gcongr
          _ ≤ 20 * N / √L := by
              have : 0 ≤ N / √(L : ℝ) := by positivity
              rw [show 2 * (N : ℝ) * (4 / √L) = 8 * (N / √L) by ring,
                show 20 * (N : ℝ) / √L = 20 * (N / √L) by ring]
              linarith

end CubeTiling
