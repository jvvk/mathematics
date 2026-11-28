import Mathlib
import LeanProofs.Staircase.Nice

/-!
# Small frequencies (CF8): the per-block average and the reduction to `lem:nice`

For a useful block (`Useful.Useful`) the swap factor `|cos (θ w / 2)|` is at most `ρ₀ = cos (1/2)` when
`1 ≤ θ κ L^{3/2} ≤ 2`; so on a nice fibre `h → h'` (even heights) the factor averages to at most
`1 - p₁ (1 - ρ₀)` by Lemma `lem:useful`. With `BlockProd.block_prod` and `ListSwap.list_swap_bound`,
  `‖∑_{DL n} e^{iθJ}‖ ≤ ∑_{DL n} (1 - p₁(1 - ρ₀))^{#nice}`.
-/

open Finset Complex Staircase.Reflection Staircase.QChain Staircase.ListSwap Staircase.BlockProd
  Staircase.Useful Staircase.Nice

namespace Staircase.SmallFreq

/-- `|cos x| ≤ cos (1/2)` for `1/2 ≤ |x| ≤ 2`. -/
lemma abs_cos_le {x : ℝ} (h1 : 1 / 2 ≤ |x|) (h2 : |x| ≤ 2) : |Real.cos x| ≤ Real.cos (1 / 2) := by
  rw [← Real.cos_abs x]
  set y := |x|
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases hy : y ≤ Real.pi / 2
  · have hc : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hy⟩
    rw [abs_of_nonneg hc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h1
  · push_neg at hy
    have hc : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hy.le (by linarith)
    rw [abs_of_nonpos hc, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)

lemma one_sub_rho : (1 : ℝ) / 16 ≤ 1 - Real.cos (1 / 2) := by
  have h := Real.cos_bound (x := 1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at h
  norm_num at h
  linarith [h.2]

lemma X_ups (c : List Bool) : QJump.X c = 2 * (ups c : ℤ) - c.length := by
  induction c with
  | nil => simp [QJump.X, endpt, ups]
  | cons b c ih =>
    rw [QJump.X_cons, ih]
    cases b <;> simp [step, ups, List.count_cons] <;> push_cast <;> ring

/-- For a useful block, the swap factor is at most `cos (1/2)`. -/
lemma factor_useful (L : ℕ) (θ : ℝ) (hθ : 0 < θ) (hu1 : 1 ≤ θ * κ * L * Real.sqrt L)
    (hu2 : θ * κ * L * Real.sqrt L ≤ 2) (h : ℤ) (c : List Bool) (hc : c.length = 2 * L) (hU : Useful L h c) :
    |Real.cos (θ * wB L h c / 2)| ≤ Real.cos (1 / 2) := by
  obtain ⟨hnn, he1, he2⟩ := hU
  have h1 : (c.take L).length = L := by rw [List.length_take, hc]; omega
  have h2 : (c.drop L).length = L := by rw [List.length_drop, hc]; omega
  have hX : ((QJump.X (c.take L) - QJump.X (c.drop L) : ℤ) : ℝ) =
      2 * (((ups (c.take L) : ℤ) - ups (c.drop L) : ℤ) : ℝ) := by
    rw [X_ups, X_ups, h1, h2]; push_cast; ring
  rw [hX, abs_mul, abs_two] at he1 he2
  have hw : wB L h c = (L : ℤ) * ((ups (c.drop L) : ℤ) - ups (c.take L)) := by
    unfold wB; rw [if_pos hnn]
  rw [hw]
  apply abs_cos_le
  · rw [abs_div, abs_mul, abs_of_pos hθ, abs_two]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),
      show ((ups (c.drop L) : ℝ) - ups (c.take L)) = -((ups (c.take L) : ℝ) - ups (c.drop L)) by ring, abs_neg]
    have : κ * Real.sqrt L ≤ |((ups (c.take L) : ℝ) - ups (c.drop L))| := by
      have := he1; push_cast at this; linarith
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have : θ * κ * L * Real.sqrt L ≤ θ * (L * |((ups (c.take L) : ℝ) - ups (c.drop L))|) := by
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hθ.le hL); nlinarith
    linarith
  · rw [abs_div, abs_mul, abs_of_pos hθ, abs_two]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),
      show ((ups (c.drop L) : ℝ) - ups (c.take L)) = -((ups (c.take L) : ℝ) - ups (c.drop L)) by ring, abs_neg]
    have : |((ups (c.take L) : ℝ) - ups (c.drop L))| ≤ 2 * κ * Real.sqrt L := by
      have := he2; push_cast at this; linarith
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have : θ * (L * |((ups (c.take L) : ℝ) - ups (c.drop L))|) ≤ θ * (L * (2 * κ * Real.sqrt L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hL) hθ.le
    nlinarith

/-- Nice and even boundary heights. -/
def NiceP (L : ℕ) (h h' : ℤ) : Prop := NiceR L h h' ∧ Even h ∧ Even h'

/-- On a nice fibre the factor averages to at most `1 - p₁ (1 - cos (1/2))`. -/
lemma fibre_avg (L : ℕ) (hL : L₀ ≤ L) (θ : ℝ) (hθ : 0 < θ) (hu1 : 1 ≤ θ * κ * L * Real.sqrt L)
    (hu2 : θ * κ * L * Real.sqrt L ≤ 2) (h h' : ℤ) (hn : NiceP L h h') :
    ∑ c ∈ words (2 * L), (if nnB h c = true ∧ endpt h c = h' then |Real.cos (θ * wB L h c / 2)| else 0) ≤
      (1 - (2 : ℝ) ^ (-(E : ℤ)) * (1 - Real.cos (1 / 2))) *
        ((words (2 * L)).filter (fun c => nnB h c = true ∧ endpt h c = h')).card := by
  classical
  obtain ⟨⟨ha, ha', hA⟩, hev, hev'⟩ := hn
  set S := (words (2 * L)).filter (fun c => nnB h c = true ∧ endpt h c = h')
  set U := (words (2 * L)).filter (fun c => (nnB h c = true ∧ endpt h c = h') ∧ Useful L h c)
  have hU := useful_count L hL h h' hev hev' ha ha' hA
  have hρ := one_sub_rho
  have hρ1 : Real.cos (1 / 2) ≤ 1 := Real.cos_le_one _
  -- split the sum over useful and other blocks
  have hsum : ∑ c ∈ words (2 * L), (if nnB h c = true ∧ endpt h c = h' then |Real.cos (θ * wB L h c / 2)| else 0)
      ≤ (S.card : ℝ) - (1 - Real.cos (1 / 2)) * U.card := by
    rw [← sum_filter]
    have hUS : U ⊆ S := fun c hc => by
      simp only [U, S, mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
    rw [← sum_sdiff hUS]
    have h1 : ∑ c ∈ U, |Real.cos (θ * wB L h c / 2)| ≤ U.card * Real.cos (1 / 2) := by
      have := sum_le_sum (s := U) (g := fun _ => Real.cos (1 / 2)) fun c hc => by
        simp only [U, mem_filter, mem_words] at hc
        exact factor_useful L θ hθ hu1 hu2 h c hc.1 hc.2.2
      rwa [sum_const, nsmul_eq_mul] at this
    have h2 : ∑ c ∈ S \ U, |Real.cos (θ * wB L h c / 2)| ≤ (S \ U).card := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_le_sum fun c _ => by simpa using Real.abs_cos_le_one _
    have h3 : ((S \ U).card : ℝ) = S.card - U.card := by
      have := card_sdiff_add_card_eq_card hUS
      have : ((S \ U).card : ℝ) + U.card = S.card := by exact_mod_cast this
      linarith
    nlinarith
  refine hsum.trans ?_
  have hc : 0 ≤ 1 - Real.cos (1 / 2) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hU hc]

lemma htH_even (L b : ℕ) (l : List Bool) (hb : 2 * L * b ≤ l.length) : Even (htH 0 L b l) := by
  unfold htH
  have h := X_parity (l.take (2 * L * b))
  rw [List.length_take, min_eq_left hb] at h
  have h2 : Even ((2 * L * b : ℕ) : ℤ) := ⟨L * b, by push_cast; ring⟩
  have : Even (QJump.X (l.take (2 * L * b))) := by have := h.sub h2; simpa using this
  rw [QJump.endpt_shift]; simpa using this

open Classical in
/-- **Reduction to `lem:nice`.** For fixed `L` with `1 ≤ θκL^{3/2} ≤ 2`. -/
theorem reduce (n L m : ℕ) (hL : L₀ ≤ L) (hm : 2 * L * m ≤ n) (hm16 : 16 ≤ m) (hn : 1 ≤ n) (θ : ℝ)
    (hθ : 0 < θ) (hu1 : 1 ≤ θ * κ * L * Real.sqrt L) (hu2 : θ * κ * L * Real.sqrt L ≤ 2) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ ≤
      (Real.exp (-((2 : ℝ) ^ (-(E : ℤ)) * m / 32)) + 16 * Real.exp (-(m / 32))) * (QCompare.DL n).card := by
  set q : ℝ := (2 : ℝ) ^ (-(E : ℤ)) * (1 - Real.cos (1 / 2))
  set r : ℝ := 1 - q
  have hρ := one_sub_rho
  have hρ1 : Real.cos (1 / 2) ≤ 1 := Real.cos_le_one _
  have hp1 : (2 : ℝ) ^ (-(E : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hp0 : (0 : ℝ) < 2 ^ (-(E : ℤ)) := by positivity
  have hq0 : 0 ≤ q := mul_nonneg hp0.le (by linarith)
  have hc0 : 0 ≤ Real.cos (1 / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hq1 : q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 - Real.cos (1 / 2) ≤ 1 by linarith) hp0.le
    rw [mul_one] at h
    exact h.trans hp1
  have hr0 : 0 ≤ r := by linarith
  -- step 1: the swap bound
  have h1 := list_swap_bound n L m (by omega) θ
  refine h1.trans ?_
  -- step 2: conditioning on the block heights
  have hbp := block_prod L (2 * n - 2 * L * m) 0 (fun h c => |Real.cos (θ * wB L h c / 2)|)
    (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _) (NiceP L) r hr0
    (fun h h' hn' => fibre_avg L hL θ hθ hu1 hu2 h h' hn') m 0
  have hw : words (2 * L * m + (2 * n - 2 * L * m)) = words (2 * n) := by congr 1; omega
  rw [hw] at hbp
  have hDL : ∀ (F : List Bool → ℝ), ∑ l ∈ QCompare.DL n, F l =
      ∑ l ∈ words (2 * n), (if nnB 0 l = true ∧ endpt 0 l = 0 then F l else 0) := fun F => by
    unfold QCompare.DL; rw [sum_filter]
  have h2 : ∑ l ∈ QCompare.DL n, ∏ b ∈ range m, |Real.cos (θ * w L b l / 2)| ≤
      ∑ l ∈ QCompare.DL n, ∏ b ∈ range m, (if NiceP L (htH 0 L b l) (htH 0 L (b + 1) l) then r else 1) := by
    rw [hDL, hDL]; exact hbp
  refine h2.trans ?_
  -- step 3: the product is `r^{#nice}` and `#nice ≥ m/2` off a small set
  have hpt : ∀ l ∈ QCompare.DL n,
      ∏ b ∈ range m, (if NiceP L (htH 0 L b l) (htH 0 L (b + 1) l) then r else 1) ≤
        Real.exp (-((2 : ℝ) ^ (-(E : ℤ)) * m / 32)) + (if (nNice L m l : ℝ) < m / 2 then 1 else 0) := by
    intro l hl
    have hlen : l.length = 2 * n := by simp only [QCompare.DL, mem_filter, mem_words] at hl; exact hl.1
    have hprod : ∏ b ∈ range m, (if NiceP L (htH 0 L b l) (htH 0 L (b + 1) l) then r else 1) = r ^ nNice L m l := by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      unfold nNice
      congr 1
      congr 1
      refine filter_congr fun b hb => ?_
      have := mem_range.1 hb
      unfold NiceP
      have e1 := htH_even L b l (by nlinarith)
      have e2 := htH_even L (b + 1) l (by nlinarith)
      tauto
    rw [hprod]
    have hrexp : r ^ nNice L m l ≤ Real.exp (-q * nNice L m l) := by
      rw [show -q * (nNice L m l : ℝ) = (nNice L m l : ℕ) * (-q) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hr0 (by have := Real.add_one_le_exp (-q); simp only [r]; linarith) _
    split_ifs with hs
    · have : r ^ nNice L m l ≤ 1 := pow_le_one₀ hr0 (by linarith)
      have : 0 ≤ Real.exp (-((2 : ℝ) ^ (-(E : ℤ)) * m / 32)) := (Real.exp_pos _).le
      linarith
    · push_neg at hs
      refine le_trans hrexp ?_
      rw [add_zero]
      apply Real.exp_le_exp.2
      have : (2 : ℝ) ^ (-(E : ℤ)) / 16 ≤ q := by
        simp only [q]; nlinarith
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
  have hnice := nice_lemma n L m hL hm hm16 hn
  have : (((QCompare.DL n).filter (fun l => (nNice L m l : ℝ) < m / 2)).card : ℝ) ≤
      16 * Real.exp (-(m / 32)) * (QCompare.DL n).card := hnice
  nlinarith

/-- `κ^{2/3} = 2^{-16/3}` lies in `[2^{-6}, 2^{-5}]`. -/
lemma kappa_pow : (2 : ℝ) ^ (-(6 : ℤ)) ≤ κ ^ ((2 : ℝ) / 3) ∧ κ ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (-(5 : ℤ)) := by
  have hk : (0 : ℝ) < κ := by unfold κ; norm_num
  set x := κ ^ ((2 : ℝ) / 3)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hk _
  have hx3 : x ^ 3 = (2 : ℝ) ^ (-(16 : ℤ)) := by
    simp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
    unfold κ; norm_num
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) hx0.le (by norm_num : (3 : ℕ) ≠ 0), hx3]; norm_num
  · rw [← pow_le_pow_iff_left₀ hx0.le (by positivity) (by norm_num : (3 : ℕ) ≠ 0), hx3]; norm_num

set_option maxHeartbeats 2000000 in
/-- **Small frequencies.** For `0 < θ < θ₁ = 2^{-44}` and `n θ^{2/3} ≥ 2^{12}`. -/
theorem small_freq (n : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < (2 : ℝ) ^ (-(44 : ℤ)))
    (hnθ : (2 : ℝ) ^ 12 ≤ n * θ ^ ((2 : ℝ) / 3)) :
    ‖∑ l ∈ QCompare.DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ ≤
      34 * Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * θ ^ ((2 : ℝ) / 3))) * (QCompare.DL n).card := by
  have hk : (0 : ℝ) < κ := by unfold κ; norm_num
  have hkθ : 0 < κ * θ := mul_pos hk hθ0
  set y := (κ * θ) ^ ((1 : ℝ) / 3)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hkθ _
  have hy3 : y ^ 3 = κ * θ := by
    simp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hkθ.le]; norm_num
  have hy2 : y ^ 2 = κ ^ ((2 : ℝ) / 3) * θ ^ ((2 : ℝ) / 3) := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkθ.le, Real.mul_rpow hk.le hθ0.le]; norm_num
  obtain ⟨hkp1, hkp2⟩ := kappa_pow
  have hθp : 0 ≤ θ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hθ0.le _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- `y` is tiny
  have hysmall : y ^ 2 ≤ (2 : ℝ) ^ (-(34 : ℤ)) := by
    have h3 : y ^ 3 < (2 : ℝ) ^ (-(52 : ℤ)) := by
      rw [hy3]; unfold κ
      calc 1 / 256 * θ < 1 / 256 * (2 : ℝ) ^ (-(44 : ℤ)) := by gcongr
        _ = (2 : ℝ) ^ (-(52 : ℤ)) := by norm_num
    have hy17 : y < (2 : ℝ) ^ (-(17 : ℤ)) := by
      by_contra hcon; push_neg at hcon
      have : ((2 : ℝ) ^ (-(17 : ℤ))) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by positivity) hcon 3
      have : ((2 : ℝ) ^ (-(17 : ℤ))) ^ 3 = 2 ^ (-(51 : ℤ)) := by norm_num
      have : (2 : ℝ) ^ (-(52 : ℤ)) < 2 ^ (-(51 : ℤ)) := by norm_num
      linarith
    have : y ^ 2 < ((2 : ℝ) ^ (-(17 : ℤ))) ^ 2 := pow_lt_pow_left₀ hy17 hy0.le (by norm_num)
    have e : ((2 : ℝ) ^ (-(17 : ℤ))) ^ 2 = 2 ^ (-(34 : ℤ)) := by norm_num
    linarith
  have hyhalf : y ^ 2 ≤ 1 / 2 := le_trans hysmall (by norm_num)
  -- `n y² ≥ 2^6`
  have hny : (2 : ℝ) ^ 6 ≤ n * y ^ 2 := by
    rw [hy2]
    have : (2 : ℝ) ^ (-(6 : ℤ)) * (n * θ ^ ((2 : ℝ) / 3)) ≤ n * (κ ^ ((2 : ℝ) / 3) * θ ^ ((2 : ℝ) / 3)) := by
      nlinarith [mul_le_mul_of_nonneg_right hkp1 (mul_nonneg hn0 hθp)]
    have h2 : (2 : ℝ) ^ (-(6 : ℤ)) * 2 ^ 12 = 2 ^ 6 := by norm_num
    nlinarith
  -- the block length
  set L := ⌈1 / y ^ 2⌉₊
  have hL1 : 1 / y ^ 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hL2 : (L : ℝ) < 1 / y ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hy2pos : 0 < y ^ 2 := by positivity
  have hbig : (2 : ℝ) ^ 34 ≤ 1 / y ^ 2 := by
    rw [le_div_iff₀ hy2pos]
    have : (2 : ℝ) ^ 34 * 2 ^ (-(34 : ℤ)) = 1 := by norm_num
    nlinarith
  have hL0 : L₀ ≤ L := by
    have : ((L₀ : ℕ) : ℝ) ≤ L := by unfold L₀; push_cast; linarith
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith [show (0 : ℝ) < 2 ^ 34 by positivity]
  -- `1 ≤ θ κ L^{3/2} ≤ 2`
  have hsL : 1 / y ≤ Real.sqrt L := by
    rw [show 1 / y = Real.sqrt ((1 / y) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [div_pow, one_pow]; exact hL1)
  have hu1 : 1 ≤ θ * κ * L * Real.sqrt L := by
    have : θ * κ * L * Real.sqrt L ≥ y ^ 3 * (1 / y ^ 2) * (1 / y) := by
      rw [show θ * κ = y ^ 3 by rw [hy3]; ring]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hL1 (by positivity)) hsL (by positivity) (by positivity)
    have e : y ^ 3 * (1 / y ^ 2) * (1 / y) = 1 := by field_simp
    linarith
  have hu2 : θ * κ * L * Real.sqrt L ≤ 2 := by
    set s := 1 + y ^ 2
    have hs1 : s ≤ 3 / 2 := by simp only [s]; linarith
    have hLs : (L : ℝ) ≤ s / y ^ 2 := by simp only [s]; rw [add_div, div_self hy2pos.ne']; linarith
    have hsq : Real.sqrt L ≤ Real.sqrt s / y := by
      rw [show Real.sqrt s / y = Real.sqrt (s / y ^ 2) by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hy0.le]]
      exact Real.sqrt_le_sqrt hLs
    have hss : s * Real.sqrt s ≤ 2 := by
      have h0 : 0 ≤ s * Real.sqrt s := by positivity
      have : (s * Real.sqrt s) ^ 2 ≤ 2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : 0 ≤ s := by positivity
        nlinarith
      nlinarith
    have : θ * κ * L * Real.sqrt L ≤ y ^ 3 * (s / y ^ 2) * (Real.sqrt s / y) := by
      rw [show θ * κ = y ^ 3 by rw [hy3]; ring]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hLs (by positivity)) hsq (Real.sqrt_nonneg _) (by positivity)
    have e : y ^ 3 * (s / y ^ 2) * (Real.sqrt s / y) = s * Real.sqrt s := by field_simp
    linarith
  -- the number of blocks
  set m := n / (2 * L)
  have hm : 2 * L * m ≤ n := Nat.mul_div_le n (2 * L)
  have hmlow : (n : ℝ) * y ^ 2 / 3 - 1 ≤ m := by
    have h1 : (n : ℝ) / (2 * L) - 1 ≤ m := by
      have hLn : 0 < L := by exact_mod_cast hLpos
      have := Nat.lt_div_mul_add (a := n) (b := 2 * L) (Nat.mul_pos two_pos hLn)
      have : (n : ℝ) < m * (2 * L) + 2 * L := by exact_mod_cast this
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (n : ℝ) * y ^ 2 / 3 ≤ n / (2 * L) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (L : ℝ) * y ^ 2 ≤ 3 / 2 := by
        have := mul_le_mul_of_nonneg_right hL2.le hy2pos.le
        rw [add_mul, div_mul_cancel₀ _ hy2pos.ne'] at this; linarith
      nlinarith
    linarith
  have hm16 : 16 ≤ m := by
    have : (16 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := by
    by_contra h; push_neg at h
    have : n = 0 := by omega
    rw [this] at hnθ; simp at hnθ; linarith [show (0 : ℝ) < 2 ^ 12 by positivity]
  have hred := reduce n L m hL0 hm hm16 hn1 θ hθ0 hu1 hu2
  refine hred.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  -- `e^{-p₁m/32} + 16 e^{-m/32} ≤ 34 e^{-2^{-(E+13)} n θ^{2/3}}`
  have hp0 : (0 : ℝ) < 2 ^ (-(E : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(E : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : Real.exp (-(m / 32 : ℝ)) ≤ Real.exp (-((2 : ℝ) ^ (-(E : ℤ)) * m / 32)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hmθ : (2 : ℝ) ^ (-(8 : ℤ)) * (n * θ ^ ((2 : ℝ) / 3)) - 1 ≤ m := by
    have : (2 : ℝ) ^ (-(8 : ℤ)) * (n * θ ^ ((2 : ℝ) / 3)) ≤ n * y ^ 2 / 3 := by
      rw [hy2]
      have : (2 : ℝ) ^ (-(8 : ℤ)) * 3 ≤ 2 ^ (-(6 : ℤ)) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right hkp1 (mul_nonneg hn0 hθp)]
    linarith
  have e2 : Real.exp (-((2 : ℝ) ^ (-(E : ℤ)) * m / 32)) ≤
      2 * Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * θ ^ ((2 : ℝ) / 3))) := by
    have hz : (2 : ℝ) ^ (-((E : ℤ) + 13)) = 2 ^ (-(E : ℤ)) / 32 * 2 ^ (-(8 : ℤ)) := by
      rw [show (-((E : ℤ) + 13)) = -(E : ℤ) + -(5 : ℤ) + -(8 : ℤ) by ring, zpow_add₀ (by norm_num),
        zpow_add₀ (by norm_num)]; norm_num; ring
    have hle : -((2 : ℝ) ^ (-(E : ℤ)) * m / 32) ≤
        2 ^ (-(E : ℤ)) / 32 + -((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * θ ^ ((2 : ℝ) / 3)) := by
      rw [hz]; nlinarith
    have h2 : Real.exp ((2 : ℝ) ^ (-(E : ℤ)) / 32) ≤ 2 := by
      have : (2 : ℝ) ^ (-(E : ℤ)) / 32 ≤ 1 / 2 := by linarith
      calc Real.exp ((2 : ℝ) ^ (-(E : ℤ)) / 32) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 this
        _ ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
    calc Real.exp (-((2 : ℝ) ^ (-(E : ℤ)) * m / 32))
        ≤ Real.exp ((2 : ℝ) ^ (-(E : ℤ)) / 32 + -((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * θ ^ ((2 : ℝ) / 3))) :=
          Real.exp_le_exp.2 hle
      _ = Real.exp ((2 : ℝ) ^ (-(E : ℤ)) / 32) *
            Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * θ ^ ((2 : ℝ) / 3))) := Real.exp_add _ _
      _ ≤ 2 * Real.exp (-((2 : ℝ) ^ (-((E : ℤ) + 13)) * n * θ ^ ((2 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  nlinarith [Real.exp_pos (-(m / 32 : ℝ))]

end Staircase.SmallFreq
