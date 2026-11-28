import LeanProofs.Slit236.Decorated

/-!
# Stanley's Problems 236–237: 237(d), `b_{2i,0}(2n) = (i/n) C(2i,i) C(2n,n-i) 4^(n-i)`

The note's proof. Grade by length and record the horizontal increment as a power of `Y` (shifted by the size).
* Diagonal walks ending at `(2i, 0)` are the words of diagonal atoms with positive partial increments; by Lemma 4(ii)
  (`coeff_rec`) their counts are determined by the cyclic weights `c_d(r, d)`, `d ≥ 1`.
* Decorated bridges (all words of decorated primitive bridges, increment `0`) have the recursion of Lemma 4(i) with
  cyclic weight `h_j 4^(r-j) F(2j, r-j)` at core semilength `j` and size `r` (`card_deco`), which is `c_d(r, 2j)`
  (`cycle_weight_237d`); the diagonal cyclic weights at odd increments vanish.
* So the two counts agree (`Wg_eq_of_cg_eq`), and the decorated bridges are counted directly: a bridge of length
  `2i`, a forest of `2i` trees with `n - i` internal vertices, and four colours per internal vertex.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset Polynomial

/-! ### The decorated side -/

section Dec

variable (N : ℕ)

/-- Weight of a decorated primitive bridge: `Y^(2j + size) X^size`. -/
noncomputable def wdec (a : DA N) : ℚ[X][X] := C ((X : ℚ[X]) ^ (a.1.1.length + sizeD a.1)) * X ^ sizeD a.1

/-- The atom series. -/
noncomputable def Adec : ℚ[X][X] := ∑ a : DA N, wdec N a

lemma wW_wdec (u : List (DA N)) :
    wW (wdec N) u = C ((X : ℚ[X]) ^ ((Bw u).length + sizeW u)) * X ^ sizeW u := by
  induction u with
  | nil => simp [wW, Bw, sizeW]
  | cons a u ih =>
    simp only [wW, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, wdec]
    simp only [Bw, sizeW, List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, map_pow, pow_add,
      map_mul]
    ring

lemma sum_wW_AW (K : ℕ) : ∑ u ∈ AW (DA N) K, wW (wdec N) u = Adec N ^ K := by
  induction K with
  | zero => rw [sum_AW_zero]; simp [wW]
  | succ K ih =>
    rw [sum_AW_succ, pow_succ, Adec, mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [wW, List.map_cons, List.prod_cons]
    rw [← Finset.mul_sum]; exact congrArg _ ih

lemma sizeD_pos (a : DA N) : 1 ≤ sizeD a.1 := by
  have := List.length_pos_of_ne_nil (valid_of a).1.1; unfold sizeD; omega

lemma X_dvd_Adec : (X : ℚ[X][X]) ∣ Adec N :=
  Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (dvd_pow_self X (by have := sizeD_pos N a; omega)) _

lemma coeff_Adec_pow {k a : ℕ} (h : a < k) : (Adec N ^ k).coeff a = 0 := by
  obtain ⟨q, hq⟩ := X_dvd_Adec N
  rw [hq, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

lemma rec_dec (K : ℕ) : ((K + 1 : ℕ) : ℚ) • Adec N ^ (K + 1) =
    ∑ j ∈ range (K + 1), Adec N ^ (j + 1) * Adec N ^ (K - j) := by
  rw [Finset.sum_congr rfl fun j hj => by rw [← pow_add, show j + 1 + (K - j) = K + 1 by
    rw [Finset.mem_range] at hj; omega], Finset.sum_const, Finset.card_range, nsmul_eq_mul, Algebra.smul_def,
    map_natCast]

lemma coeff_wW_wdec (u : List (DA N)) (m e : ℕ) :
    ((wW (wdec N) u).coeff m).coeff e = if sizeW u = m ∧ (Bw u).length + sizeW u = e then 1 else 0 := by
  rw [wW_wdec, coeff_C_mul_X_pow]
  by_cases h1 : m = sizeW u
  · rw [if_pos h1, coeff_X_pow]
    by_cases h2 : e = (Bw u).length + sizeW u
    · rw [if_pos h2, if_pos ⟨h1.symm, h2.symm⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2.symm)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1.symm), coeff_zero]

lemma coeff_Adec_pow_eq (K m e : ℕ) : ((Adec N ^ K).coeff m).coeff e =
    (((AW (DA N) K).filter fun u => sizeW u = m ∧ (Bw u).length + sizeW u = e).card : ℚ) := by
  classical
  rw [← sum_wW_AW, finsetSum_coeff, finsetSum_coeff, ← sum_ite_card]
  exact Finset.sum_congr rfl fun u _ => coeff_wW_wdec N u m e

lemma Bw_even {N : ℕ} (u : List (DA N)) : Even (Bw u).length := by
  have := Bw_closed u; rw [inc_pm_eq] at this; exact ⟨(Bw u).count true, by omega⟩

lemma Bw_le_sizeW {N : ℕ} (u : List (DA N)) : (Bw u).length ≤ sizeW u := by rw [sizeW_eq]; omega

lemma Bw_ge_length {N : ℕ} : ∀ u : List (DA N), u.length ≤ (Bw u).length
  | [] => by simp
  | a :: u => by
    have := Bw_ge_length u; have := List.length_pos_of_ne_nil (valid_of a).1.1
    simp only [Bw, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at *; omega

end Dec

/-! ### The diagonal side -/

lemma inc_dh_ge (w : List DStep) : -(w.length : ℤ) ≤ inc dh w := by
  induction w with
  | nil => simp [inc]
  | cons x w ih => rw [inc_cons]; simp only [dh, List.length_cons]; cases x.1 <;> simp <;> omega

lemma hM_D {N : ℕ} (a : GBA dv N) : 0 ≤ ginc dh a + ((1 : ℕ) : ℤ) * gsz a := by
  have := inc_dh_ge a.1; simp only [ginc, gsz, Nat.cast_one, one_mul]; omega

lemma gsz_pos {N : ℕ} (a : GBA dv N) : 1 ≤ gsz a := gszB_pos a

lemma gcyc (N m : ℕ) (hm : m ≤ N) (d : ℤ) : cyc (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) m d = cdw m d := by
  rw [cyc, cdw]
  have h := gsum_atoms (vh := dv) N m hm (fun w => if inc dh w = d then 1 else 0)
  rw [Finset.sum_filter]
  rw [show (∑ w ∈ CW dv m, if inc dh w = d then ((zeros dv w : ℕ) : ℚ)⁻¹ else 0) =
      ∑ w ∈ CW dv m, (if inc dh w = d then (1 : ℚ) else 0) / zeros dv w from
    Finset.sum_congr rfl fun w _ => by split_ifs <;> simp, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sgw_one, ginc_flat]
  by_cases h1 : sz gsz u = m <;> by_cases h2 : inc dh (gflat u) = d <;> simp [h1, h2]

lemma bS_eq_posCount (m : ℕ) (hm : 1 ≤ m) (i : ℤ) :
    (bS i 0 m : ℚ) = posCount (ginc dh) gsz (fun _ : GBA dv m => (1 : ℚ)) m i := by
  classical
  have hw : (bS i 0 m : ℚ) = ∑ w ∈ CW dv m, (if GOnSlit dv dh w ∧ inc dh w = i then (1 : ℚ) else 0) := by
    rw [bS, CW, sum_ite_card, Finset.filter_filter]
    exact Nat.cast_inj.2 (congrArg Finset.card (Finset.filter_congr fun w _ => by tauto))
  rw [hw, ← gsum_atoms_one (vh := dv) m m le_rfl hm, posCount]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [gonSlit_flat, ← ginc_flat, sgw_one]
  by_cases h1 : sz gsz u = m <;> by_cases h2 : PosA (ginc dh) u <;> by_cases h3 : inc (ginc dh) u = i <;>
    simp [h1, h2, h3]

/-! ### Matching cyclic weights -/

lemma sum_BR_inv (r j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
    ∑ k ∈ range (2 * r + 1), (k : ℚ)⁻¹ * (BR (2 * j) k).card = 4 ^ j / (2 * j) := by
  rw [← sum_inv_zeros_bridge j hj, sum_fiber_zeros (CW pm (2 * j)) (2 * j) (fun x hx => (mem_CW.1 hx).1)
    (fun k => (k : ℚ)⁻¹)]
  rw [← Finset.sum_range_add_sum_Ico _ (show 2 * j + 1 ≤ 2 * r + 1 by omega),
    Finset.sum_eq_zero (s := Finset.Ico (2 * j + 1) (2 * r + 1)) fun k hk => by
      rw [Finset.mem_Ico] at hk
      rw [show (BR (2 * j) k).card = 0 by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hl, -, hz⟩ := mem_BR.1 hx
        have := zc_le_length (f := pm) 0 x; rw [← zeros_eq_zc, hz, hl] at this; omega]; simp, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BR]; ring

lemma card_KC_forest (r j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
    ((KC (2 * r) (2 * j)).card : ℚ) = forest (2 * j) (r - j) := by
  have h := cycle_lemma (r - j) (2 * j) (by omega)
  rw [show 2 * (r - j) + 2 * j = 2 * r by omega] at h
  rw [forest]
  have hr : ((2 * r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * r ≠ 0)
  have h' : ((2 * r : ℕ) : ℚ) * (KC (2 * r) (2 * j)).card = ((2 * j : ℕ) : ℚ) * ((2 * r).choose (r - j) : ℚ) := by
    exact_mod_cast h
  rw [show (2 : ℚ) * ((r - j : ℕ) : ℚ) + ((2 * j : ℕ) : ℚ) = ((2 * r : ℕ) : ℚ) by
    push_cast [Nat.cast_sub hjr]; ring, show 2 * (r - j) + 2 * j = 2 * r by omega]
  field_simp
  linarith

lemma no_word {N K m e : ℕ}
    (h : ∀ u : List (DA N), u.length = K → sizeW u = m → (Bw u).length + sizeW u = e → False) :
    ((AW (DA N) K).filter fun u => sizeW u = m ∧ (Bw u).length + sizeW u = e).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu; rw [Finset.mem_filter, mem_AW] at hu; exact h u hu.1 hu.2.1 hu.2.2

lemma cg_match (N m e : ℕ) (hm : m ≤ 2 * N) :
    (if 0 < (e : ℤ) - ((1 : ℕ) : ℤ) * (m : ℤ) then cdw m ((e : ℤ) - ((1 : ℕ) : ℤ) * (m : ℤ)) else 0) =
      ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ *
        (((AW (DA N) k).filter fun u => sizeW u = m ∧ (Bw u).length + sizeW u = e).card : ℚ) := by
  classical
  simp only [Nat.cast_one, one_mul]
  have hzero : (∀ K, ∀ u : List (DA N), u.length = K → sizeW u = m → (Bw u).length + sizeW u = e → False) →
      ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ *
        (((AW (DA N) k).filter fun u => sizeW u = m ∧ (Bw u).length + sizeW u = e).card : ℚ) = 0 := by
    intro h; exact Finset.sum_eq_zero fun k _ => by rw [no_word (h k)]; simp
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  swap
  · -- odd size: no words and no walks
    rw [hzero (fun K u _ hs _ => by
      have h1 := sizeW_eq u; obtain ⟨c, hc⟩ := Bw_even u; omega)]
    split_ifs
    · exact cd_odd r _
    · rfl
  rw [← two_mul]
  by_cases hd : (e : ℤ) - ((2 * r : ℕ) : ℤ) ≤ 0
  · rw [if_neg (by omega)]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [no_word (fun u hl hs he => by have := Bw_ge_length u; push_cast at hd; omega)]; simp
  rw [if_pos (by omega)]
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, e = 2 * r + d := ⟨e - 2 * r, by push_cast at hd; omega⟩
  subst hd'
  have hdz : ((2 * r + d : ℕ) : ℤ) - ((2 * r : ℕ) : ℤ) = (d : ℤ) := by push_cast; ring
  rw [hdz]
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | hdo
  · rw [← two_mul]
    have hj1 : 1 ≤ j := by push_cast at hd; omega
    by_cases hjr : j ≤ r
    · have hce := cd_even r (by omega) j hjr
      push_cast at hce ⊢
      rw [hce]
      have hcard : ∀ k, ((AW (DA N) k).filter fun u => sizeW u = 2 * r ∧ (Bw u).length + sizeW u = 2 * r + 2 * j) =
          ((AW (DA N) k).filter fun u => sizeW u = 2 * r ∧ (Bw u).length = 2 * j) := fun k =>
        Finset.filter_congr fun u _ => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      simp only [hcard, card_deco N r j _ (by omega) hjr]
      push_cast
      have hsum : ∑ k ∈ range (2 * r + 1), (k : ℚ)⁻¹ * ((BR (2 * j) k).card * (KC (2 * r) (2 * j)).card *
          4 ^ (r - j)) = (4 ^ j / (2 * j)) * ((KC (2 * r) (2 * j)).card * 4 ^ (r - j)) := by
        rw [← sum_BR_inv r j hj1 hjr, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum, card_KC_forest r j hj1 hjr]
      have := cycle_weight_237d r j hj1 hjr
      push_cast at this
      rw [← this]; ring
    · rw [cd_eq, show ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) by push_cast; ring, NS_two,
        if_neg (by rw [abs_of_nonneg (by positivity)]; push_cast; omega), Nat.cast_zero, mul_zero]
      symm
      have h0 := hzero (fun K u _ hs he => by have := Bw_le_sizeW u; omega)
      simpa only [two_mul] using h0
  · rw [cd_eq, NS_eq_zero_of_odd (by
      intro h; obtain ⟨c, hc⟩ := hdo; obtain ⟨c', hc'⟩ := h; omega), Nat.cast_zero, mul_zero]
    symm
    have h0 := hzero (fun K u _ hs he => by obtain ⟨c, hc⟩ := Bw_even u; obtain ⟨c', hc'⟩ := hdo; omega)
    simpa only [two_mul] using h0

/-! ### 237(d) -/

lemma sum_card_BR (i n : ℕ) (hin : i ≤ n) :
    ∑ K ∈ range (2 * n + 1), ((BR (2 * i) K).card : ℚ) = (2 * i).choose i := by
  have h := Finset.card_eq_sum_card_fiberwise (f := zeros pm) (s := CW pm (2 * i)) (t := range (2 * n + 1))
    (fun x hx => by
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, zeros_eq_zc]
      have := zc_le_length (f := pm) 0 x; rw [(mem_CW.1 hx).1] at this; omega)
  have hc : (CW pm (2 * i)).card = (2 * i).choose i := by
    have := NS_two i 0
    rw [if_pos (by simp)] at this
    simp only [mul_zero, sub_zero, Int.toNat_natCast] at this
    rw [← this]; rfl
  rw [hc] at h
  exact_mod_cast h.symm

/-- **237(d)**: `b_{2i,0}(2n) = (i/n) C(2i,i) C(2n,n-i) 4^(n-i)` for `1 ≤ i ≤ n`. -/
theorem b2i0 (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    (bS (2 * i : ℕ) 0 (2 * n) : ℚ) = (i : ℚ) / n * (2 * i).choose i * (2 * n).choose (n - i) * 4 ^ (n - i) := by
  classical
  set N := 2 * n
  have key := Wg_eq_of_cg_eq (S := ℚ[X]) (WK2_zero (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) 1)
    (WK2_rec_smul (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) 1) (vE2 (fun _ : GBA dv N => (1 : ℚ)) gsz_pos)
    (vW2 (fun _ : GBA dv N => (1 : ℚ)) gsz_pos) (fun K => Adec n ^ K) (fun k => Adec n ^ k) (pow_zero _)
    (rec_dec n) (fun k a h => coeff_Adec_pow n h) (fun K b h => coeff_Adec_pow n h) N (fun m hm => by
      ext e
      rw [cg_coeff (fun _ : GBA dv N => (1 : ℚ)) hM_D]
      rw [show (if 0 < (e : ℤ) - ((1 : ℕ) : ℤ) * (m : ℤ) then
          cyc (ginc dh) gsz (fun _ : GBA dv N => (1 : ℚ)) m ((e : ℤ) - ((1 : ℕ) : ℤ) * (m : ℤ)) else 0) =
          (if 0 < (e : ℤ) - ((1 : ℕ) : ℤ) * (m : ℤ) then cdw m ((e : ℤ) - ((1 : ℕ) : ℤ) * (m : ℤ)) else 0) by
        split_ifs <;> [rw [gcyc N m hm]; rfl]]
      rw [cg_match n m e (by omega), cg, finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [algebraMap_eq, coeff_C_mul, coeff_Adec_pow_eq])
  have hc := congrArg (fun p => Polynomial.coeff p (2 * i + 2 * n)) key
  have hpos := posCount_eq (fun _ : GBA dv N => (1 : ℚ)) hM_D N (2 * i : ℕ)
  rw [if_pos (by positivity), show (((2 * i : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (N : ℤ)).toNat = 2 * i + 2 * n by
    push_cast; omega, hc] at hpos
  rw [bS_eq_posCount N (by omega), hpos, Wg, finsetSum_coeff]
  simp only [coeff_Adec_pow_eq]
  have hcard : ∀ K, ((AW (DA n) K).filter fun u => sizeW u = N ∧ (Bw u).length + sizeW u = 2 * i + 2 * n) =
      ((AW (DA n) K).filter fun u => sizeW u = 2 * n ∧ (Bw u).length = 2 * i) := fun K =>
    Finset.filter_congr fun u _ => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  simp only [hcard, card_deco n n i _ le_rfl hin]
  push_cast
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_card_BR i n hin, card_KC_forest n i hi hin]
  have := count_237d n i hi hin
  linarith

end Slit236
