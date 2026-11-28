import LeanProofs.Slit236.Shapiro
import LeanProofs.Slit236.Pos2

/-!
# Stanley's Problems 236–237: the endpoint `(1,1)`, 236(d)

* `aS_eq_posCount`: walks on the slit plane ending at `(i, 0)` are the words of bilateral atoms with positive partial
  increments and increment `i`.
* `a20`: by Lemma 4(ii) with total increment `2` (`pos_two`), `a_{2,0}(2n) = c_s(2n, 2) + ½ ∑_m T_m T_{2n-m}`
  `= (1/2n) C(4n, 2n-2) + ½ K_n`.
* `last_step`: sorting walks ending at `(1,0)` by their last step, `C_{2n+1} = a_{2,0}(2n) + 2 a_{1,1}(2n)`.
* **`a11`** (236(d)): `a_{1,1}(2n) = 4^(n-1) C_n + ½ C_{2n}` for `n ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

lemma inc_hd_ge (w : List Step) : -(w.length : ℤ) ≤ inc hd w := by
  induction w with
  | nil => simp [inc]
  | cons x w ih => rcases x with b | b <;> [skip; cases b] <;> simp [inc_cons, hd] <;> omega

lemma hM_BA {N : ℕ} (a : BA N) : 0 ≤ incB a + ((1 : ℕ) : ℤ) * szB a := by
  have := inc_hd_ge a.1; simp only [incB, szB, Nat.cast_one, one_mul]; omega

lemma szB_pos' {N : ℕ} (a : BA N) : 1 ≤ szB a := szB_pos a

/-- **Walks ending at `(i, 0)` are positive words of atoms.** -/
lemma aS_eq_posCount (m : ℕ) (hm : 1 ≤ m) (i : ℤ) :
    (aS i 0 m : ℚ) = posCount incB szB (fun _ : BA m => (1 : ℚ)) m i := by
  classical
  have hw : (aS i 0 m : ℚ) = ∑ w ∈ CW hv m, (if OnSlit w ∧ inc hd w = i then (1 : ℚ) else 0) := by
    rw [aS, CW, sum_ite_card, Finset.filter_filter]
    exact Nat.cast_inj.2 (congrArg Finset.card (Finset.filter_congr fun w _ => by tauto))
  rw [hw, ← sum_atoms_one m m le_rfl hm, posCount]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [onSlit_flat, ← inc_flat, sgw_one]
  by_cases h1 : sz szB u = m <;> by_cases h2 : PosA incB u <;> by_cases h3 : inc incB u = i <;>
    simp [h1, h2, h3]

/-- `T_m` and the cyclic weight `c_s(m, 1)`. -/
lemma T_eq (j : ℕ) : cs j 1 = if Odd j then cat j else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [if_neg (by simp), cs]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Finset.mem_filter, mem_CW] at hw
    obtain ⟨⟨hl, -⟩, hi⟩ := hw
    rw [List.length_eq_zero_iff.1 hl] at hi; simp [inc] at hi
  · rw [← aS_one_eq_cs j hj, cor7 j hj]

lemma sum_T_T (n : ℕ) : ∑ j ∈ range (2 * n + 1), cs j 1 * cs (2 * n - j) 1 = Kc n := by
  rw [sum_even_odd_q (fun j => cs j 1 * cs (2 * n - j) 1), Kc]
  rw [Finset.sum_eq_zero (fun k _ => by
    rw [T_eq (2 * k), if_neg (by rw [Nat.not_odd_iff_even]; exact ⟨k, by ring⟩), zero_mul]), zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [T_eq, T_eq, if_pos ⟨k, rfl⟩, if_pos ⟨n - k - 1, by omega⟩, show 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 by omega]

/-- **`a_{2,0}(2n) = (1/2n) C(4n, 2n-2) + ½ K_n`**, by Lemma 4(ii) at total increment `2`. -/
theorem a20 (n : ℕ) (hn : 1 ≤ n) :
    (aS 2 0 (2 * n) : ℚ) = ((4 * n).choose (2 * n - 2) : ℚ) / (2 * n) + (1 / 2) * Kc n := by
  rw [aS_eq_posCount (2 * n) (by omega) 2, pos_two szB_pos' hM_BA (2 * n) (by omega)]
  have hcyc : ∀ j ≤ 2 * n, cyc incB szB (fun _ : BA (2 * n) => (1 : ℚ)) j 1 = cs j 1 :=
    fun j hj => cyc_BA (2 * n) j hj 1
  have hsum : ∑ j ∈ range (2 * n + 1), cyc incB szB (fun _ : BA (2 * n) => (1 : ℚ)) j 1 *
      cyc incB szB (fun _ : BA (2 * n) => (1 : ℚ)) (2 * n - j) 1 = Kc n := by
    rw [← sum_T_T]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hcyc j (by omega), hcyc (2 * n - j) (by omega)]
  rw [cyc_BA (2 * n) (2 * n) le_rfl 2, hsum]
  have h6 := lemma6 (2 * n) (by omega) 2
  rw [if_pos ⟨⟨n - 1, by push_cast; omega⟩, by rw [abs_of_nonneg (by norm_num)]; push_cast; omega⟩,
    show ((2 * n : ℕ) : ℤ) - 2 = ((2 * n - 2 : ℕ) : ℤ) by push_cast [show 2 ≤ 2 * n by omega]; ring,
    Int.toNat_natCast, show 2 * (2 * n) = 4 * n by ring] at h6
  have hn0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have : cs (2 * n) 2 = ((4 * n).choose (2 * n - 2) : ℚ) / (2 * n) := by
    rw [eq_div_iff (by push_cast at hn0; exact hn0), mul_comm]; push_cast at h6; exact h6
  rw [this]

/-! ### The last step -/

open Classical in
lemma last_step (m : ℕ) (hm : 1 ≤ m) : aS 1 0 (m + 1) = aS 2 0 m + 2 * aS 1 1 m := by
  classical
  set T := (univ : Finset Step).sigma fun s => (AW Step m).filter fun w =>
    OnSlit w ∧ inc hd w + hd s = 1 ∧ inc hv w + hv s = 0
  have hbij : aS 1 0 (m + 1) = T.card := by
    rw [aS]
    refine Finset.card_nbij' (fun p => ⟨p.getLastD (.inr true), p.dropLast⟩) (fun x => x.2 ++ [x.1]) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hp
      obtain ⟨hl, hs, h1, h2⟩ := hp
      have hne : p ≠ [] := by rintro rfl; simp at hl
      obtain ⟨w, s, rfl⟩ : ∃ w s, p = w ++ [s] := ⟨p.dropLast, p.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and, Finset.mem_coe,
        Finset.mem_filter, mem_AW, List.dropLast_concat, List.getLastD_concat]
      simp only [List.length_append, List.length_singleton] at hl
      rw [inc_append, inc_cons, inc_nil, add_zero] at h1 h2
      refine ⟨by omega, fun t ht htw h0 => ?_, h1, h2⟩
      have := hs t ht (by simp; omega) (by rw [take_append_single htw]; exact h0)
      rwa [take_append_single htw] at this
    · rintro ⟨s, w⟩ hx
      simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and, Finset.mem_coe,
        Finset.mem_filter, mem_AW] at hx
      obtain ⟨hl, hs, h1, h2⟩ := hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW]
      have e1 : inc hd (w ++ [s]) = 1 := by rw [inc_append, inc_cons, inc_nil, add_zero]; exact h1
      have e2 : inc hv (w ++ [s]) = 0 := by rw [inc_append, inc_cons, inc_nil, add_zero]; exact h2
      refine ⟨by simp [hl], fun t ht htl h0 => ?_, e1, e2⟩
      by_cases htw : t ≤ w.length
      · rw [take_append_single htw] at h0 ⊢; exact hs t ht htw h0
      · rw [List.take_of_length_le (by simp at htl ⊢; omega), e1]; norm_num
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hp
      have hne : p ≠ [] := by rintro rfl; simp at hp
      obtain ⟨w, s, rfl⟩ : ∃ w s, p = w ++ [s] := ⟨p.dropLast, p.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      simp [List.dropLast_concat, List.getLastD_concat]
    · rintro ⟨s, w⟩ _; simp
  rw [hbij, Finset.card_sigma, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
  have hA : ∀ (i j : ℤ), ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = i ∧ inc hv w = j).card = aS i j m :=
    fun i j => rfl
  have e : ∀ (a b : ℤ) (i j : ℤ), a + i = 1 → b + j = 0 →
      ((AW Step m).filter fun w => OnSlit w ∧ inc hd w + i = 1 ∧ inc hv w + j = 0).card = aS a b m := by
    intro a b i j hi hj
    rw [← hA]; congr 1; exact Finset.filter_congr fun w _ => by constructor <;> rintro ⟨h0, h1, h2⟩ <;>
      exact ⟨h0, by omega, by omega⟩
  rw [e 1 (-1) (hd (.inl true)) (hv (.inl true)) (by simp [hd]) (by simp [hv]),
    e 1 1 (hd (.inl false)) (hv (.inl false)) (by simp [hd]) (by simp [hv]),
    e 0 0 (hd (.inr true)) (hv (.inr true)) (by simp [hd]) (by simp [hv]),
    e 2 0 (hd (.inr false)) (hv (.inr false)) (by simp [hd]) (by simp [hv]), aS_reflect]
  have h00 : aS 0 0 m = 0 := by
    rw [aS, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_filter, mem_AW] at hw
    have := hw.2.1 m hm (by omega) (by rw [List.take_of_length_le (by omega)]; exact hw.2.2.2)
    rw [List.take_of_length_le (by omega), hw.2.2.1] at this; omega
  rw [h00]; ring

/-- **236(d)**: `a_{1,1}(2n) = 4^(n-1) C_n + ½ C_{2n}` for `n ≥ 1`. -/
theorem a11 (n : ℕ) (hn : 1 ≤ n) : (aS 1 1 (2 * n) : ℚ) = 4 ^ (n - 1) * cat n + cat (2 * n) / 2 := by
  have hl := last_step (2 * n) (by omega)
  have h7 := cor7 (2 * n + 1) (by omega)
  rw [if_pos ⟨n, rfl⟩] at h7
  have h20 := a20 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hb := binom_236d k
  have hsplit := cat_odd_split (k + 1)
  have hsh := shapiro (k + 1)
  have hl' : (aS 1 0 (2 * (k + 1) + 1) : ℚ) = aS 2 0 (2 * (k + 1)) + 2 * aS 1 1 (2 * (k + 1)) := by
    exact_mod_cast hl
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at hsplit h7 hl'
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hb h20 hl' ⊢
  rw [show k + 1 - 1 = k by omega]
  push_cast at hb h20
  rw [show (2 : ℚ) * (k + 1) = 2 * k + 2 by ring] at h20
  rw [show 4 * (k + 1) = 4 * k + 4 by ring] at hb h20
  have hsh' : Hc (k + 1) = 4 * (4 ^ k * cat (k + 1)) := by rw [hsh, pow_succ]; ring
  have hb' : ((4 * k + 4).choose (2 * k) : ℚ) / (2 * k + 2) = cat (2 * k + 3) / 2 - cat (2 * k + 2) := by
    rw [show (2 * k + 2 : ℚ) = 2 * (k + 1) by ring]; exact hb
  linarith

end Slit236
