import LeanProofs.Slit236.GenAtoms
import LeanProofs.Slit236.Shapiro

/-!
# Stanley's Problems 236–237: diagonal walks, the cyclic weight `c_d` and 237(e)

A diagonal step is a pair of signs `(x, y)` (`DStep = Bool × Bool`): the two coordinates are independent walks with
steps `±1`. Cut at the visits to the axis; atoms are zero-free pieces of the vertical coordinate.

* **`cd_eq`**: a walk from the axis to the axis is a vertical bridge with a horizontal word attached, so
  `∑ 1/k(w) = (∑_B 1/k(B)) · #(horizontal words)`; for length `2r` and displacement `2j` this is
  `c_d(r, 2j) = h_r C(2r, r+j) = 4^r/(2r) · C(2r, r+j)` (`cd_even`, by Lemma 5).
* **`bB00`** (237(e)): `b̄_{0,0}(2n) = 4^n C_n`. By Lemma 4(i) the barred loops are determined by `c_d(r, 0)`, which is
  `4^r g_r`, the cyclic weight of irreducible Dyck paths with four-coloured up-steps (`rec_double`, `rec_scale`:
  grading by length and colouring by `4^(semilength)`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset PowerSeries

/-- Diagonal steps `(x, y)`. -/
abbrev DStep := Bool × Bool

/-- Vertical displacement. -/
def dv (s : DStep) : ℤ := pm s.2

/-- Horizontal displacement. -/
def dh (s : DStep) : ℤ := pm s.1

lemma inc_dv (w : List DStep) : inc dv w = inc pm (w.map Prod.snd) := by simp only [inc, List.map_map]; rfl

lemma inc_dh (w : List DStep) : inc dh w = inc pm (w.map Prod.fst) := by simp only [inc, List.map_map]; rfl

lemma zeros_dv (w : List DStep) : zeros dv w = zeros pm (w.map Prod.snd) := by
  unfold zeros
  rw [List.length_map]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  rw [inc_dv, List.map_take]

open Classical in
/-- `b_{i,j}(n)`. -/
noncomputable def bS (i j : ℤ) (n : ℕ) : ℕ :=
  ((AW DStep n).filter fun w => GOnSlit dv dh w ∧ inc dh w = i ∧ inc dv w = j).card

open Classical in
/-- `b̄_{i,j}(n)`. -/
noncomputable def bB (i j : ℤ) (n : ℕ) : ℕ :=
  ((AW DStep n).filter fun w => GOnBarred dv dh w ∧ inc dh w = i ∧ inc dv w = j).card

/-- The diagonal cyclic weight on walks of length `L` and displacement `i`. -/
noncomputable def cdw (L : ℕ) (i : ℤ) : ℚ :=
  ∑ w ∈ (CW dv L).filter (fun w => inc dh w = i), ((zeros dv w : ℕ) : ℚ)⁻¹

/-- **A word of diagonal atoms is a vertical bridge with a horizontal word attached.** -/
theorem cd_eq (L : ℕ) (i : ℤ) :
    cdw L i = (∑ b ∈ CW pm L, ((zeros pm b : ℕ) : ℚ)⁻¹) * NS L i := by
  classical
  rw [cdw, NS, ← sum_ite_card, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_filter]
  refine Finset.sum_nbij' (fun w => (w.map Prod.snd, w.map Prod.fst)) (fun p => p.2.zip p.1) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, mem_CW, Finset.mem_product, mem_AW] at hw ⊢
    exact ⟨⟨by simp [hw.1], by rw [← inc_dv]; exact hw.2⟩, by simp [hw.1]⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, mem_AW, mem_CW] at hp ⊢
    refine ⟨by simp [hp.1.1, hp.2], ?_⟩
    rw [inc_dv, List.map_snd_zip (by omega)]; exact hp.1.2
  · intro w _
    show (w.map Prod.fst).zip (w.map Prod.snd) = w
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, mem_AW, mem_CW] at hp
    show ((b.zip a).map Prod.snd, (b.zip a).map Prod.fst) = (a, b)
    rw [List.map_snd_zip (by omega), List.map_fst_zip (by omega)]
  · intro w _
    simp only [inc_dh, zeros_dv]
    by_cases h2 : inc pm (w.map Prod.fst) = i <;> simp [h2]

lemma sum_inv_zeros_bridge (r : ℕ) (hr : 1 ≤ r) :
    ∑ b ∈ CW pm (2 * r), ((zeros pm b : ℕ) : ℚ)⁻¹ = 4 ^ r / (2 * r) := by
  have h := lemma5_bridge r hr
  have h2 : ((2 * r : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast at h2 ⊢; field_simp

lemma CW_odd (r : ℕ) : CW pm (2 * r + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  obtain ⟨hl, hi⟩ := mem_CW.1 hb
  rw [inc_pm_eq, hl] at hi; omega

/-- **`c_d(r, 2j) = 4^r/(2r) · C(2r, r+j)`.** -/
theorem cd_even (r : ℕ) (hr : 1 ≤ r) (j : ℕ) (hj : j ≤ r) :
    cdw (2 * r) (2 * j) = 4 ^ r / (2 * r) * ((2 * r).choose (r + j) : ℚ) := by
  rw [cd_eq, sum_inv_zeros_bridge r hr]
  congr 1
  have h := NS_two r j
  rw [if_pos (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj)] at h
  rw [h, show ((r : ℤ) - j).toNat = r - j by omega, Nat.choose_symm_of_eq_add (show 2 * r = (r - j) + (r + j) by omega)]

lemma cd_odd (r : ℕ) (i : ℤ) : cdw (2 * r + 1) i = 0 := by
  rw [cd_eq, CW_odd]; simp

/-! ### Lemma 4 under regrading and colouring -/

lemma sum_range_two_mul (f : ℕ → ℚ) (n : ℕ) :
    ∑ m ∈ range (2 * n), f m = ∑ k ∈ range n, f (2 * k) + ∑ k ∈ range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => f (2 * k)), Finset.sum_range_succ (fun k => f (2 * k + 1))]; ring

/-- **Grading by length instead of semilength.** -/
theorem rec_double {a α : ℕ → ℚ} {N : ℕ} (ha : Rec a α N) :
    Rec (fun L => if Even L then a (L / 2) else 0) (fun M => if Even M then α (M / 2) else 0) (2 * N) := by
  rw [rec_iff] at ha ⊢
  refine ⟨by simp [ha.1], fun L hL => ?_⟩
  rcases Nat.even_or_odd L with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul, sum_range_two_mul, if_pos ⟨n, by ring⟩, show 2 * n / 2 = n by omega]
    rw [Finset.sum_eq_zero (fun k _ => by
      rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩)]; ring), zero_add]
    have h := ha.2 n (by omega)
    have e : ∀ k ∈ range n, ((2 * k + 1 + 1 : ℕ) : ℚ) * (if Even (2 * k + 1 + 1) then α ((2 * k + 1 + 1) / 2) else 0) *
        (if Even (2 * n - 1 - (2 * k + 1)) then a ((2 * n - 1 - (2 * k + 1)) / 2) else 0) =
        2 * (((k + 1 : ℕ) : ℚ) * α (k + 1) * a (n - 1 - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_pos ⟨k + 1, by ring⟩, if_pos ⟨n - 1 - k, by omega⟩, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * n - 1 - (2 * k + 1)) / 2 = n - 1 - k by omega]
      push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← h]; push_cast; ring
  · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩), mul_zero, Finset.sum_range_succ,
      sum_range_two_mul]
    symm
    rw [Finset.sum_eq_zero (fun k _ => by
      rw [if_neg (show ¬ Even (2 * k + 1) by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩)]; ring), zero_add,
      Finset.sum_eq_zero (fun k hk => by
        rw [Finset.mem_range] at hk
        rw [if_neg (show ¬ Even (2 * n + 1 - 1 - (2 * k + 1)) by rw [Nat.not_even_iff_odd]; exact ⟨n - k - 1, by omega⟩)]
        ring), zero_add, if_neg (show ¬ Even (2 * n + 1) by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩)]
    ring

/-- **Colouring**: weight `c^size`. -/
theorem rec_scale {a α : ℕ → ℚ} {N : ℕ} (c : ℚ) (ha : Rec a α N) :
    Rec (fun n => c ^ n * a n) (fun m => c ^ m * α m) N := by
  refine ⟨by simp [ha.1], ?_⟩
  have hr : ∀ f : ℕ → ℚ, mk (fun n => c ^ n * f n) = rescale c (mk f) := by
    intro f; ext n; rw [coeff_mk, coeff_rescale, coeff_mk]
  have hD : ∀ F, Dop (rescale c F) = rescale c (Dop F) := by
    intro F; ext n; rw [coeff_Dop, coeff_rescale, coeff_rescale, coeff_Dop]; ring
  rw [hr, hr, hD, hD, ← map_mul]
  intro n hn
  rw [coeff_rescale, coeff_rescale, ha.2 n hn]

/-! ### 237(e) -/

lemma bal_ginc_iff {N : ℕ} (u : List (GBA dv N)) :
    Bal (ginc dh) u ↔ GOnBarred dv dh (gflat u) ∧ inc dh (gflat u) = 0 := by
  rw [Bal, gonBarred_flat, ginc_flat]

lemma Wc_D (N L : ℕ) (hL : L ≤ N) (hL1 : 1 ≤ L) :
    Wc (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) L = bB 0 0 L := by
  classical
  rw [Wc_eq]
  have h := gsum_atoms_one (vh := dv) N L hL hL1 (fun w => if GOnBarred dv dh w ∧ inc dh w = 0 then 1 else 0)
  have e : (bB 0 0 L : ℚ) = ∑ w ∈ CW dv L, (if GOnBarred dv dh w ∧ inc dh w = 0 then (1 : ℚ) else 0) := by
    rw [bB, CW, sum_ite_card, Finset.filter_filter]
    exact Nat.cast_inj.2 (congrArg Finset.card (Finset.filter_congr fun w _ => by tauto))
  rw [e, ← h]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sgw_one, bal_ginc_iff]
  by_cases h1 : GOnBarred dv dh (gflat u) ∧ inc dh (gflat u) = 0 <;> by_cases h2 : sz gsz u = L <;> simp [h1, h2]

lemma cw_D (N m : ℕ) (hm : m ≤ N) : cw (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) m = cdw m 0 := by
  have h := gsum_atoms (vh := dv) N m hm (fun w => if inc dh w = 0 then 1 else 0)
  rw [cw_eq, cdw, Finset.sum_filter]
  rw [show (∑ w ∈ CW dv m, if inc dh w = 0 then ((zeros dv w : ℕ) : ℚ)⁻¹ else 0) =
      ∑ w ∈ CW dv m, (if inc dh w = 0 then (1 : ℚ) else 0) / zeros dv w from
    Finset.sum_congr rfl fun w _ => by split_ifs <;> simp, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sgw_one, ginc_flat]
  by_cases h1 : inc dh (gflat u) = 0 <;> by_cases h2 : sz gsz u = m <;> simp [h1, h2]

/-- **237(e)**: `b̄_{0,0}(2n) = 4^n C_n`. -/
theorem bB00 (n : ℕ) : (bB 0 0 (2 * n) : ℚ) = 4 ^ n * cat n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : bB 0 0 0 = 1 := by
      rw [bB, Finset.card_eq_one]; refine ⟨[], ?_⟩
      ext w; simp only [Finset.mem_filter, mem_AW, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun t _ _ => by simp [inc], by simp [inc], by simp [inc]⟩
    rw [this]; simp [cat]
  set N := 2 * n
  set aL : ℕ → ℚ := fun L => Wc (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) L
  set αL : ℕ → ℚ := fun L => cw (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) L
  have hL : Rec aL αL N := (rec_iff _ _ _).2 ⟨by simp [aL, Wc, WK_zero], fun L _ => lemma4i (ginc dh) _ gszB_pos L⟩
  set aD : ℕ → ℚ := fun k => Wc incD szD (fun _ : ID n => (1 : ℚ)) k
  set αD : ℕ → ℚ := fun k => cw incD szD (fun _ : ID n => (1 : ℚ)) k
  have hD : Rec aD αD n := (rec_iff _ _ _).2 ⟨by simp [aD, Wc, WK_zero], fun k _ => lemma4i incD _ szD_pos k⟩
  have hD4 := rec_scale 2 (rec_double hD)
  have hc : ∀ M, 1 ≤ M → M ≤ N → αL M = 2 ^ M * (if Even M then αD (M / 2) else 0) := by
    intro M hM1 hMN
    simp only [αL, αD]
    rw [cw_D N M hMN]
    rcases Nat.even_or_odd M with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, if_pos ⟨r, by ring⟩, show 2 * r / 2 = r by omega, cw_ID n r (by omega) (by omega)]
      have := cd_even r (by omega) 0 (by omega)
      simp only [Nat.cast_zero, mul_zero, add_zero] at this
      rw [this, pow_mul]; norm_num; ring
    · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩), cd_odd]; ring
  have key := rec_unique hL hD4 hc N le_rfl
  simp only [aL, aD] at key
  rw [← Wc_D N N le_rfl (by omega), key, if_pos ⟨n, by ring⟩, show N / 2 = n by omega, Wc_ID n n le_rfl, card_DP,
    cat_eq_catalan, pow_mul]
  norm_num

end Slit236
