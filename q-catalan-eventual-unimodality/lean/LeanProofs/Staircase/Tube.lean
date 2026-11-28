import Mathlib
import LeanProofs.Staircase.ChunkTube
import LeanProofs.Staircase.QJump
import LeanProofs.Staircase.TwoBarrier

/-!
# Proposition `prop:tube` (CF4b)

For `K ≥ 0`, `0 < ρ ≤ 1`, `ε = ρ/64`, `r = ⌈max(1024/ρ², 64K/ρ, 2)⌉`, `D = (2K/r + 2ε)√(2r)`, `c_D = e^{-D²}/4`
and `L ≥ L_T = ⌈max(2r, 64/ρ², 4/ε², 32r(D+2)²)⌉`, every `x` attainable for `L` with `|x| ≤ K√L` satisfies
  `τ · F_L(x) ≤ #{words of length L from 0 to x with |S_k - kx/L| ≤ ρ√L for all k}`,
`τ = (1/√2)(ε/2)^{r-1}(c_D/2)^r`. Proof as in the paper, through the chunking count `ChunkTube.chunk_count`:
chunk times `⌊iL/r⌋`, waypoints of the right parity within `ε√L` of the chord, the band `|S - y| ≤ M - 1` with
`M = ⌊ρ√L/4⌋`, the two-barrier bound (`TwoBarrier.two_barrier`) and Lemma `lem:binom`(c) (`BinomBounds.p_ge`).
-/

open Finset Staircase.Reflection Staircase.QChain Staircase.ChunkTube Staircase.BinomBounds

namespace Staircase.Tube

/-! ## Walls, shifts and bands -/

lemma confB_iff (lo hi : ℤ) : ∀ (l : List Bool) (a : ℤ),
    confB lo hi a l = true ↔ ∀ k ≤ l.length, lo ≤ endpt a (l.take k) ∧ endpt a (l.take k) ≤ hi := by
  intro l
  induction l with
  | nil => intro a; simp [confB, endpt]
  | cons b l ih =>
    intro a
    simp only [confB, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ k hk
      cases k with
      | zero => simpa [endpt] using h0
      | succ k => simpa [endpt] using h k (by omega)
    · intro h
      refine ⟨by simpa [endpt] using h 0 (by omega), fun k hk => ?_⟩
      simpa [endpt] using h (k + 1) (by omega)

lemma confB_shift (lo hi z : ℤ) : ∀ (l : List Bool) (a : ℤ),
    confB (lo + z) (hi + z) (a + z) l = confB lo hi a l := by
  intro l
  induction l with
  | nil => intro a; simp only [confB]; congr 1; apply propext; omega
  | cons b l ih =>
    intro a
    simp only [confB]
    rw [show a + z + step b = a + step b + z by ring, ih]
    congr 1; congr 1; apply propext; omega

lemma cnt_shift (lo hi : ℤ) (L : ℕ) (a x : ℤ) : cnt lo hi L a x = cnt (lo - a) (hi - a) L 0 (x - a) := by
  unfold cnt
  congr 1
  refine filter_congr fun l _ => ?_
  have h1 := confB_shift (lo - a) (hi - a) a l 0
  rw [show lo - a + a = lo by ring, show hi - a + a = hi by ring, zero_add] at h1
  rw [h1, QJump.endpt_shift a l, QJump.endpt_shift 0 l]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩

lemma band_iff (M y : ℤ) (c : List Bool) :
    Band (((M - 1 : ℤ)) : ℝ) y c ↔ confB (y - (M - 1)) (y + (M - 1)) y c = true := by
  rw [confB_iff]
  unfold Band
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -(M - 1) ≤ endpt y (c.take k) - y := by exact_mod_cast h1
    have h2' : endpt y (c.take k) - y ≤ M - 1 := by exact_mod_cast h2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor
    · have : -(M - 1) ≤ endpt y (c.take k) - y := by omega
      exact_mod_cast (by exact_mod_cast this : (-(M - 1 : ℤ) : ℝ) ≤ ((endpt y (c.take k) - y : ℤ) : ℝ))
    · have : endpt y (c.take k) - y ≤ M - 1 := by omega
      exact_mod_cast this

lemma bandCount_eq (M : ℤ) (m : ℕ) (y y' : ℤ) :
    bandCount (((M - 1 : ℤ)) : ℝ) m y y' = cnt (-M + 1) (M - 1) m 0 (y' - y) := by
  classical
  have h1 : bandCount (((M - 1 : ℤ)) : ℝ) m y y' = cnt (y - (M - 1)) (y + (M - 1)) m y y' := by
    unfold bandCount cnt
    congr 1
    ext c
    simp only [mem_filter, band_iff]
    tauto
  rw [h1, cnt_shift]
  congr 1 <;> ring

/-- At least half of the bridges stay in the band when `2 e^{-M²/(m+1)} ≤ 1/2`. -/
lemma band_lower (m : ℕ) (M d : ℤ) (hM : 1 ≤ M) (hd : 2 * |d| ≤ M) (hA : Attainable m d)
    (hexp : 2 * Real.exp (-((M : ℝ) ^ 2 / (m + 1))) ≤ 1 / 2) :
    2 ^ m * p m d / 2 ≤ (cnt (-M + 1) (M - 1) m 0 d : ℝ) := by
  have h := TwoBarrier.two_barrier m M d hM hd hA
  have hall : (cnt (-m) m m 0 d : ℝ) = 2 ^ m * p m d := by
    rw [← TwoBarrier.F_eq_p, BridgeReflection.free_count _ _ _ m 0 (by simp) (by simp), sub_zero]
  have hp := TwoBarrier.p_pos_of_attainable hA
  have hpos : (0 : ℝ) < 2 ^ m * p m d := by positivity
  rw [hall, div_le_iff₀ hpos] at h
  nlinarith

/-! ## Waypoints -/

/-- Integers `y ≡ T (mod 2)` with `|y - c| ≤ e`: `⌊e⌋` of them, spaced by `2`. -/
noncomputable def wp (T : ℕ) (c e : ℝ) : Finset ℤ :=
  (range ⌊e⌋₊).image (fun j : ℕ => (if Even (⌈c - e⌉ + T) then ⌈c - e⌉ else ⌈c - e⌉ + 1) + 2 * j)

lemma wp_mem (T : ℕ) (c e : ℝ) {y : ℤ} (hy : y ∈ wp T c e) : |(y : ℝ) - c| ≤ e ∧ Even (y + T) := by
  simp only [wp, mem_image, mem_range] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  have hj' : (j : ℝ) + 1 ≤ e := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ ⌊e⌋₊ := by exact_mod_cast hj
    have h2 : (⌊e⌋₊ : ℝ) ≤ e := Nat.floor_le (by
      by_contra hneg; push_neg at hneg; rw [Nat.floor_eq_zero.2 (by linarith)] at hj; omega)
    push_cast at h1; linarith
  have hA1 : c - e ≤ (⌈c - e⌉ : ℝ) := Int.le_ceil _
  have hA2 : (⌈c - e⌉ : ℝ) < c - e + 1 := Int.ceil_lt_add_one _
  split_ifs with hev
  · refine ⟨?_, ?_⟩
    · rw [abs_le]; push_cast; constructor <;> nlinarith
    · rw [show ⌈c - e⌉ + 2 * (j : ℤ) + T = (⌈c - e⌉ + T) + 2 * j by ring]
      exact hev.add (even_two_mul _)
  · refine ⟨?_, ?_⟩
    · rw [abs_le]; push_cast; constructor <;> nlinarith
    · rw [show ⌈c - e⌉ + 1 + 2 * (j : ℤ) + T = (⌈c - e⌉ + T + 1) + 2 * j by ring]
      exact (Int.not_even_iff_odd.1 hev).add_one.add (even_two_mul _)

lemma wp_card (T : ℕ) (c e : ℝ) (he : 2 ≤ e) : e / 2 ≤ ((wp T c e).card : ℝ) := by
  unfold wp
  rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
  have := Nat.lt_floor_add_one e
  linarith

/-! ## The constants -/

noncomputable def eps (ρ : ℝ) : ℝ := ρ / 64
noncomputable def rr (K ρ : ℝ) : ℕ := ⌈max (max (1024 / ρ ^ 2) (64 * K / ρ)) 2⌉₊
noncomputable def DD (K ρ : ℝ) : ℝ := (2 * K / rr K ρ + 2 * eps ρ) * Real.sqrt (2 * rr K ρ)
noncomputable def cD (K ρ : ℝ) : ℝ := 1 / 4 * Real.exp (-(DD K ρ) ^ 2)
noncomputable def LT (K ρ : ℝ) : ℕ :=
  ⌈max (max (2 * (rr K ρ : ℝ)) (64 / ρ ^ 2)) (max (4 / eps ρ ^ 2) (32 * rr K ρ * (DD K ρ + 2) ^ 2))⌉₊
noncomputable def tau (K ρ : ℝ) : ℝ :=
  1 / Real.sqrt 2 * (eps ρ / 2) ^ (rr K ρ - 1) * (cD K ρ / 2) ^ (rr K ρ)

/-- Chunk times `⌊iL/r⌋` and their increments. -/
lemma chunk_bounds (L r i : ℕ) (hr : 1 ≤ r) (hL : 2 * r ≤ L) :
    (L : ℝ) / (2 * r) ≤ (((i + 1) * L / r - i * L / r : ℕ) : ℝ) ∧
      (((i + 1) * L / r - i * L / r : ℕ) : ℝ) ≤ 2 * L / r := by
  have hmono : i * L / r ≤ (i + 1) * L / r := Nat.div_le_div_right (by nlinarith)
  rw [Nat.cast_sub hmono]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have a1 := Nat.div_mul_le_self ((i + 1) * L) r
  have a2 := Nat.lt_div_mul_add (a := (i + 1) * L) (b := r) (by omega)
  have b1 := Nat.div_mul_le_self (i * L) r
  have b2 := Nat.lt_div_mul_add (a := i * L) (b := r) (by omega)
  have a1' : (((i + 1) * L / r : ℕ) : ℝ) * r ≤ (i + 1) * L := by exact_mod_cast a1
  have a2' : ((i + 1) * L : ℝ) < (((i + 1) * L / r : ℕ) : ℝ) * r + r := by exact_mod_cast a2
  have b1' : ((i * L / r : ℕ) : ℝ) * r ≤ i * L := by exact_mod_cast b1
  have b2' : (i * L : ℝ) < ((i * L / r : ℕ) : ℝ) * r + r := by exact_mod_cast b2
  have hL' : (2 * r : ℝ) ≤ L := by exact_mod_cast hL
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hr']
    nlinarith

set_option maxHeartbeats 1000000 in
/-- One chunk: from a waypoint at time `T` to one at time `T + m`, at least `2^m c_D/(2√L)` band words. -/
lemma chunk_ok (K ρ : ℝ) (hK : 0 ≤ K) (hρ : 0 < ρ) (L : ℕ) (hL : LT K ρ ≤ L) (m : ℕ)
    (hm1 : (L : ℝ) / (2 * rr K ρ) ≤ m) (hm2 : (m : ℝ) ≤ 2 * L / rr K ρ)
    (s : ℝ) (hs : |s| ≤ K / Real.sqrt L) (T : ℕ) (y y' : ℤ)
    (hy : |(y : ℝ) - T * s| ≤ eps ρ * Real.sqrt L) (hy' : |(y' : ℝ) - (T + m : ℕ) * s| ≤ eps ρ * Real.sqrt L)
    (hpar : Even ((m : ℤ) + (y' - y))) :
    2 ^ m * cD K ρ / (2 * Real.sqrt L) ≤
      (bandCount (((⌊ρ * Real.sqrt L / 4⌋ - 1 : ℤ)) : ℝ) m y y' : ℝ) := by
  set r := rr K ρ
  set D := DD K ρ
  set M : ℤ := ⌊ρ * Real.sqrt L / 4⌋
  -- the constants
  have hr0 : (max (max (1024 / ρ ^ 2) (64 * K / ρ)) 2 : ℝ) ≤ r := Nat.le_ceil _
  have hr1 : (1024 / ρ ^ 2 : ℝ) ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr0
  have hr2 : (64 * K / ρ : ℝ) ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr0
  have hr3 : (2 : ℝ) ≤ r := le_trans (le_max_right _ _) hr0
  have hrpos : (0 : ℝ) < r := by linarith
  have hLc : ((LT K ρ : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (max (max (2 * (r : ℝ)) (64 / ρ ^ 2)) (max (4 / eps ρ ^ 2) (32 * r * (D + 2) ^ 2)) : ℝ) ≤ L :=
    le_trans (Nat.le_ceil _) hLc
  have hL1 : (2 * (r : ℝ)) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0
  have hL2 : (64 / ρ ^ 2 : ℝ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL0
  have hL4 : (32 * r * (D + 2) ^ 2 : ℝ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL0
  have hLpos : (0 : ℝ) < L := by linarith
  set sL := Real.sqrt (L : ℝ)
  have hsL : 0 < sL := Real.sqrt_pos.2 hLpos
  have hsL2 : sL ^ 2 = L := Real.sq_sqrt hLpos.le
  have hρL : 8 ≤ ρ * sL := by
    have h64 : 64 ≤ L * ρ ^ 2 := (div_le_iff₀ (by positivity)).1 hL2
    have hsq : (ρ * sL) ^ 2 = L * ρ ^ 2 := by rw [mul_pow, hsL2]; ring
    by_contra hcon
    push_neg at hcon
    have h0 : 0 ≤ ρ * sL := by positivity
    have : (ρ * sL) ^ 2 < 64 := by nlinarith
    linarith
  have hD0 : 0 ≤ D := by unfold D DD eps; positivity
  -- `M` and the chunk length
  have hM1 : (M : ℝ) ≤ ρ * sL / 4 := Int.floor_le _
  have hM2 : ρ * sL / 8 ≤ M := by have := Int.lt_floor_add_one (ρ * sL / 4); linarith
  have hMge : 1 ≤ M := by have : (1 : ℝ) ≤ M := by linarith
                          exact_mod_cast this
  have hm16 : 16 * (D + 2) ^ 2 ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hm1; nlinarith
  have hmpos : (0 : ℝ) < m := by nlinarith [sq_nonneg (D + 2)]
  have hsm : 4 * (D + 2) ≤ Real.sqrt m := by
    rw [show 4 * (D + 2) = Real.sqrt ((4 * (D + 2)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hmL : (m : ℝ) ≤ L := by
    rw [le_div_iff₀ hrpos] at hm2; nlinarith
  -- the displacement
  set d := y' - y
  have hd : |(d : ℝ)| ≤ (2 * K / r + 2 * eps ρ) * sL := by
    have e1 : |(d : ℝ)| ≤ |(y' : ℝ) - (T + m : ℕ) * s| + |(y : ℝ) - T * s| + m * |s| := by
      have hdA : (d : ℝ) = ((y' : ℝ) - (T + m : ℕ) * s) + (-((y : ℝ) - T * s)) + m * s := by
        simp only [d]; push_cast; ring
      rw [hdA]
      have h3 := abs_add_three ((y' : ℝ) - (T + m : ℕ) * s) (-((y : ℝ) - T * s)) ((m : ℝ) * s)
      have hm0 : |(m : ℝ)| = m := abs_of_nonneg (Nat.cast_nonneg m)
      rw [abs_neg, abs_mul, hm0] at h3
      exact h3
    have e2 : (m : ℝ) * |s| ≤ 2 * K / r * sL := by
      calc (m : ℝ) * |s| ≤ (2 * L / r) * (K / sL) := mul_le_mul hm2 hs (abs_nonneg _) (by positivity)
        _ = 2 * K / r * sL := by
            field_simp; rw [← hsL2]; ring
    unfold eps at hy hy' ⊢
    nlinarith
  have hsr : Real.sqrt (2 * r) * Real.sqrt m ≥ sL := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)] at hm1; nlinarith
  have hdD : |(d : ℝ)| ≤ D * Real.sqrt m := by
    calc |(d : ℝ)| ≤ (2 * K / r + 2 * eps ρ) * sL := hd
      _ ≤ (2 * K / r + 2 * eps ρ) * (Real.sqrt (2 * r) * Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hsr (by unfold eps; positivity)
      _ = D * Real.sqrt m := by simp only [D, DD]; ring
  have hdm : |(d : ℝ)| ≤ m := by
    have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmpos.le
    have : D * Real.sqrt m ≤ m := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith
  have hA : Attainable m d := ⟨by exact_mod_cast hdm, hpar⟩
  have hdρ : |(d : ℝ)| ≤ ρ * sL / 16 := by
    have : 2 * K / r ≤ ρ / 32 := by
      rw [div_le_iff₀ hrpos]; rw [div_le_iff₀ hρ] at hr2; nlinarith
    have : (2 * K / r + 2 * eps ρ) * sL ≤ ρ * sL / 16 := by unfold eps; nlinarith
    linarith
  have h2d : 2 * |d| ≤ M := by
    have : (2 * |d| : ℝ) ≤ M := by push_cast; linarith
    exact_mod_cast this
  -- the barrier
  have hexp : 2 * Real.exp (-((M : ℝ) ^ 2 / (m + 1))) ≤ 1 / 2 := by
    have hM2' : ρ ^ 2 * L / 64 ≤ (M : ℝ) ^ 2 := by
      have : (ρ * sL / 8) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hM2 2
      rw [div_pow, mul_pow, hsL2] at this; linarith
    have hm3 : (m : ℝ) + 1 ≤ 3 * L / r := by
      rw [le_div_iff₀ hrpos] at hm2 ⊢; nlinarith
    have hq : 16 / 3 ≤ (M : ℝ) ^ 2 / (m + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have : ρ ^ 2 * r ≥ 1024 := by rw [div_le_iff₀ (by positivity)] at hr1; linarith
      calc 16 / 3 * ((m : ℝ) + 1) ≤ 16 / 3 * (3 * L / r) := by gcongr
        _ = 16 * L / r := by ring
        _ ≤ ρ ^ 2 * L / 64 := by
            rw [div_le_div_iff₀ hrpos (by norm_num)]; nlinarith
        _ ≤ (M : ℝ) ^ 2 := hM2'
    have h1 : Real.exp (-((M : ℝ) ^ 2 / (m + 1))) ≤ Real.exp (-(16 / 3)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(16 / 3 : ℝ)) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (16 / 3 : ℝ); norm_num at this ⊢; linarith
    linarith
  -- the count
  rw [bandCount_eq]
  have hb := band_lower m M d hMge h2d hA hexp
  have hp := p_ge hD0 hm16 hA hdD
  have hsmL : Real.sqrt m ≤ sL := Real.sqrt_le_sqrt hmL
  have hsmpos : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
  calc 2 ^ m * cD K ρ / (2 * sL) ≤ 2 ^ m * cD K ρ / (2 * Real.sqrt m) := by
        apply div_le_div_of_nonneg_left (by unfold cD; positivity) (by positivity) (by linarith)
    _ = 2 ^ m * ((1 / 4) * Real.exp (-D ^ 2) / Real.sqrt m) / 2 := by
        unfold cD; ring
    _ ≤ 2 ^ m * p m d / 2 := by gcongr
    _ ≤ _ := hb

lemma tau_alg (a c sL q : ℝ) (k : ℕ) (hsL : 0 < sL) :
    1 / Real.sqrt 2 * (a / 2) ^ k * (c / 2) ^ (k + 1) * (q * (Real.sqrt 2 / sL)) =
      (a * sL / 2) ^ k * (q * (c / (2 * sL)) ^ (k + 1)) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs : sL ≠ 0 := hsL.ne'
  have hk : sL ^ k ≠ 0 := pow_ne_zero _ hs
  rw [mul_div_assoc, mul_pow, div_mul_eq_mul_div, div_pow, div_pow, div_pow, div_pow, mul_pow 2 sL, pow_succ sL]
  field_simp

lemma sum_increments (t : ℕ → ℕ) (htm : ∀ i, t i ≤ t (i + 1)) :
    ∀ n, ∑ j ∈ Finset.Ico 1 (n + 1), (t j - t (j - 1)) = t n - t 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega), ih, show n + 1 - 1 = n by omega]
    have h1 := htm n
    have h0 : t 0 ≤ t n := by
      clear ih; induction n with
      | zero => exact le_rfl
      | succ k ihk => exact le_trans (ihk (htm k)) (htm k)
    omega

set_option maxHeartbeats 1000000 in
/-- **Proposition `prop:tube`.** -/
theorem tube (K ρ : ℝ) (hK : 0 ≤ K) (hρ : 0 < ρ) (L : ℕ) (hL : LT K ρ ≤ L) (x : ℤ)
    (hx : Attainable L x) (hxK : |(x : ℝ)| ≤ K * Real.sqrt L) :
    tau K ρ * F L x ≤ tubeCount ((x : ℝ) / L) (ρ * Real.sqrt L) L x := by
  set r := rr K ρ
  have hr0 : (max (max (1024 / ρ ^ 2) (64 * K / ρ)) 2 : ℝ) ≤ r := Nat.le_ceil _
  have hr2 : (64 * K / ρ : ℝ) ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr0
  have hr3 : (2 : ℝ) ≤ r := le_trans (le_max_right _ _) hr0
  have hrN : 2 ≤ r := by exact_mod_cast hr3
  have hrpos : (0 : ℝ) < r := by linarith
  have hLc : ((LT K ρ : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (max (max (2 * (r : ℝ)) (64 / ρ ^ 2)) (max (4 / eps ρ ^ 2) (32 * r * (DD K ρ + 2) ^ 2)) : ℝ)
      ≤ L := le_trans (Nat.le_ceil _) hLc
  have hL1 : (2 * (r : ℝ)) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0
  have hL3 : (4 / eps ρ ^ 2 : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0
  have hL1N : 2 * r ≤ L := by exact_mod_cast hL1
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1' : 1 ≤ L := by omega
  set sL := Real.sqrt (L : ℝ)
  have hsL : 0 < sL := Real.sqrt_pos.2 hLpos
  have hsL2 : sL ^ 2 = L := Real.sq_sqrt hLpos.le
  have hε : 0 < eps ρ := by unfold eps; positivity
  set e := eps ρ * sL
  have he2 : 2 ≤ e := by
    have h4 : 4 ≤ L * eps ρ ^ 2 := (div_le_iff₀ (by positivity)).1 hL3
    have hsq : e ^ 2 = L * eps ρ ^ 2 := by simp only [e]; rw [mul_pow, hsL2]; ring
    have h0e : 0 ≤ e := by positivity
    by_contra hcon; push_neg at hcon
    have : e ^ 2 < 4 := by nlinarith
    linarith
  set s : ℝ := (x : ℝ) / L
  have hs : |s| ≤ K / sL := by
    simp only [s]; rw [abs_div, abs_of_pos hLpos, div_le_div_iff₀ hLpos hsL]
    calc |(x : ℝ)| * sL ≤ K * sL * sL := mul_le_mul_of_nonneg_right hxK hsL.le
      _ = K * L := by rw [mul_assoc, ← sq, hsL2]
  set t : ℕ → ℕ := fun i => i * L / r
  have ht0 : t 0 = 0 := by simp [t]
  have htm : ∀ i, t i ≤ t (i + 1) := fun i => Nat.div_le_div_right (by nlinarith)
  have htr : t r = L := by simp only [t]; exact Nat.mul_div_cancel_left L (by omega)
  have hmb : ∀ i, (L : ℝ) / (2 * r) ≤ ((t (i + 1) - t i : ℕ) : ℝ) ∧ ((t (i + 1) - t i : ℕ) : ℝ) ≤ 2 * L / r :=
    fun i => chunk_bounds L r i (by omega) hL1N
  set Y : ℕ → Finset ℤ := fun i =>
    if i = 0 then {0} else if i < r then wp (t i) (t i * s) e else if i = r then {x} else ∅
  have hY0 : Y 0 = {0} := by simp [Y]
  have memY : ∀ i, ∀ y ∈ Y i, i ≤ r ∧ |(y : ℝ) - t i * s| ≤ e ∧ Even (y + t i) := by
    intro i y hy
    simp only [Y] at hy
    split_ifs at hy with h0 h1 h2
    · subst h0; rw [mem_singleton] at hy; subst hy
      refine ⟨by omega, by rw [ht0]; simp; positivity, by rw [ht0]; simp⟩
    · exact ⟨h1.le, wp_mem _ _ _ hy⟩
    · subst h2; rw [mem_singleton] at hy; subst hy
      refine ⟨le_rfl, ?_, ?_⟩
      · rw [htr]; simp only [s]; rw [mul_div_cancel₀ _ hLpos.ne']; simp; positivity
      · rw [htr]; obtain ⟨-, k, hk⟩ := hx; exact ⟨k, by omega⟩
    · simp at hy
  set B : ℝ := ((⌊ρ * sL / 4⌋ - 1 : ℤ) : ℝ)
  set β : ℕ → ℕ := fun j => ⌈2 ^ (t j - t (j - 1)) * cD K ρ / (2 * sL)⌉₊
  have hR : ∀ i, B + e + ((t (i + 1) - t i : ℕ) : ℝ) * |s| ≤ ρ * sL := by
    intro i
    have hB : B ≤ ρ * sL / 4 := by
      simp only [B]; push_cast; have := Int.floor_le (ρ * sL / 4); linarith
    have hm := (hmb i).2
    have h1 : ((t (i + 1) - t i : ℕ) : ℝ) * |s| ≤ 2 * K / r * sL := by
      calc ((t (i + 1) - t i : ℕ) : ℝ) * |s| ≤ (2 * L / r) * (K / sL) :=
            mul_le_mul hm hs (abs_nonneg _) (by positivity)
        _ = 2 * K / r * sL := by field_simp; rw [← hsL2]; ring
    have h2 : 2 * K / r ≤ ρ / 32 := by
      rw [div_le_iff₀ hrpos]; rw [div_le_iff₀ hρ] at hr2; nlinarith
    simp only [e, eps]
    nlinarith
  have hβ : ∀ i, ∀ y ∈ Y i, ∀ y' ∈ Y (i + 1), β (i + 1) ≤ bandCount B (t (i + 1) - t i) y y' := by
    intro i y hy y' hy'
    obtain ⟨-, hy1, hy2⟩ := memY i y hy
    obtain ⟨-, hy1', hy2'⟩ := memY (i + 1) y' hy'
    have hT : t i + (t (i + 1) - t i) = t (i + 1) := by have := htm i; omega
    have hpar : Even (((t (i + 1) - t i : ℕ) : ℤ) + (y' - y)) := by
      rw [Nat.cast_sub (htm i)]
      have : ((t (i + 1) : ℤ) - t i) + (y' - y) = (y' + t (i + 1)) - (y + t i) := by ring
      rw [this]; exact hy2'.sub hy2
    have hc := chunk_ok K ρ hK hρ L hL (t (i + 1) - t i) (hmb i).1 (hmb i).2 s hs (t i) y y' hy1
      (by rw [hT]; exact hy1') hpar
    simp only [β, show i + 1 - 1 = i by omega]
    exact Nat.ceil_le.2 hc
  have key := chunk_count t ht0 htm Y hY0 β (fun i y hy => (memY i y hy).2.1)
    (by simp only [e, eps]; nlinarith) hR hβ (r - 1) x
    (by rw [show r - 1 + 1 = r by omega]; simp [Y, show r ≠ 0 by omega])
  rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega, htr] at key
  have keyR : ((∏ j ∈ Finset.Ico 1 r, (Y j).card : ℕ) : ℝ) * ((∏ j ∈ Finset.Ico 1 (r + 1), β j : ℕ) : ℝ) ≤
      tubeCount s (ρ * sL) L x := by exact_mod_cast key
  -- lower bounds for the two products
  have P1 : (e / 2) ^ (r - 1) ≤ ((∏ j ∈ Finset.Ico 1 r, (Y j).card : ℕ) : ℝ) := by
    push_cast
    rw [show r - 1 = (Finset.Ico 1 r).card by simp, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
    have hj' := mem_Ico.1 hj
    have : Y j = wp (t j) (t j * s) e := by simp [Y, show j ≠ 0 by omega, hj'.2]
    rw [this]; have hw := wp_card (t j) (t j * s) e he2; linarith
  have P2 : 2 ^ L * (cD K ρ / (2 * sL)) ^ r ≤ ((∏ j ∈ Finset.Ico 1 (r + 1), β j : ℕ) : ℝ) := by
    push_cast
    have hsum := sum_increments t htm r
    rw [ht0, htr, Nat.sub_zero] at hsum
    have hcD : 0 ≤ cD K ρ / (2 * sL) := by unfold cD; positivity
    calc (2 : ℝ) ^ L * (cD K ρ / (2 * sL)) ^ r
        = (∏ j ∈ Finset.Ico 1 (r + 1), (2 : ℝ) ^ (t j - t (j - 1))) *
            ∏ j ∈ Finset.Ico 1 (r + 1), (cD K ρ / (2 * sL)) := by
          rw [prod_pow_eq_pow_sum, hsum, prod_const, Nat.card_Ico, show r + 1 - 1 = r by omega]
      _ = ∏ j ∈ Finset.Ico 1 (r + 1), ((2 : ℝ) ^ (t j - t (j - 1)) * (cD K ρ / (2 * sL))) :=
          prod_mul_distrib.symm
      _ ≤ ∏ j ∈ Finset.Ico 1 (r + 1), (β j : ℝ) :=
          prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
            rw [← mul_div_assoc]; exact Nat.le_ceil _
  have h3 : (0 : ℝ) ≤ 2 ^ L * (cD K ρ / (2 * sL)) ^ r := by unfold cD; positivity
  have h4 : (0 : ℝ) ≤ ((∏ j ∈ Finset.Ico 1 r, (Y j).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlow : (e / 2) ^ (r - 1) * (2 ^ L * (cD K ρ / (2 * sL)) ^ r) ≤ tubeCount s (ρ * sL) L x :=
    le_trans (mul_le_mul P1 P2 h3 h4) keyR
  -- the upper bound for `τ F_L(x)`
  have hF : (F L x : ℝ) ≤ 2 ^ L * Real.sqrt (2 / L) := by
    rw [TwoBarrier.F_eq_p]; exact mul_le_mul_of_nonneg_left (p_le_sqrt hL1' x) (by positivity)
  have htau : 0 ≤ tau K ρ := by unfold tau cD; positivity
  refine le_trans (mul_le_mul_of_nonneg_left hF htau) (le_of_eq_of_le ?_ hlow)
  -- `τ 2^L √(2/L) = (e/2)^{r-1} 2^L (c_D/(2√L))^r`
  obtain ⟨k, hk⟩ : ∃ k, rr K ρ = k + 1 := ⟨rr K ρ - 1, by omega⟩
  have hk' : r = k + 1 := hk
  unfold tau
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) (L : ℝ), hk, hk', Nat.add_sub_cancel]
  exact tau_alg _ _ _ _ k hsL

end Staircase.Tube
