import LeanProofs.Slit236.SlitPlane
import LeanProofs.Slit236.RecAlg
import LeanProofs.Slit236.Lemma4Coeff

/-!
# Stanley's Problems 236–237: Proposition 8, barred loops and signed pairs of Dyck paths

**`prop8`**: `ā_{0,0}(m) = ∑_j (-1)^j C_j C_{m-j}`.

The proof is the note's. By Lemma 4(i) the barred loops (balanced words of bilateral atoms, `onBarred_flat`) are
determined by the cyclic weights `c_s(r, 0)`, which are `0` for odd `r` and `(1/r) C(2r, r) = 2 g_r` for even `r`
(Lemma 6). Dyck paths are words of irreducible Dyck paths (`ID`), with cyclic weight `g_r = C(2r, r)/(2r)` (Lemma 5).
In a pair `(A, B)` the pieces of `A` and of `B` sort into cycles separately; a cycle of semilength `r` carries sign `+1`
in the first colour and `(-1)^r` in the second, so the cycles have total weight `g_r (1 + (-1)^r)` (`rec_conv`,
`rec_sign`), the cyclic weight of the loops. Lemma 4 then gives equal counts (`rec_unique`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset Polynomial

/-! ### Word counts and cyclic weights as plain sums -/

section Plain

variable {A : Type*} [Fintype A] [DecidableEq A] (incA : A → ℤ) (size : A → ℕ) (sg : A → ℚ)

lemma coeff_wW_wPoly (u : List A) (n : ℕ) :
    (wW (wPoly size sg) u).coeff n = if sz size u = n then sgw sg u else 0 := by
  rw [wW_wPoly, coeff_C_mul_X_pow]
  simp only [sz, sgw, eq_comm]

open Classical in
lemma Wc_eq (n : ℕ) : Wc incA size sg n =
    ∑ K ∈ range (n + 1), ∑ u ∈ AW A K, if Bal incA u ∧ sz size u = n then sgw sg u else 0 := by
  rw [Wc]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [WK, finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_wW_wPoly]
  by_cases h1 : Bal incA u <;> by_cases h2 : sz size u = n <;> simp [h1, h2]

open Classical in
lemma cw_eq (m : ℕ) : cw incA size sg m =
    ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ * ∑ u ∈ AW A k, if inc incA u = 0 ∧ sz size u = m then sgw sg u else 0 := by
  rw [cw]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [E0, Ek, finset_sum_coeff, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_wW_wPoly]
  by_cases h1 : inc incA u = 0 <;> by_cases h2 : sz size u = m <;> simp [h1, h2]

lemma sgw_one (u : List A) : sgw (fun _ : A => (1 : ℚ)) u = 1 := by
  rw [sgw, List.map_const', List.prod_replicate, one_pow]

end Plain

/-! ### Loops -/

lemma bal_incB_iff {N : ℕ} (u : List (BA N)) :
    Bal incB u ↔ OnBarred (flat u) ∧ inc hd (flat u) = 0 := by
  rw [Bal, onBarred_flat, inc_flat]

/-- The loops: `W(n)` for bilateral atoms is `ā_{0,0}(n)`. -/
lemma Wc_BA (N n : ℕ) (hn : n ≤ N) (hn1 : 1 ≤ n) : Wc incB szB (fun _ : BA N => (1 : ℚ)) n = aB 0 0 n := by
  classical
  rw [Wc_eq]
  have h := sum_atoms_one N n hn hn1 (fun w => if OnBarred w ∧ inc hd w = 0 then 1 else 0)
  have e : (aB 0 0 n : ℚ) = ∑ w ∈ CW hv n, (if OnBarred w ∧ inc hd w = 0 then (1 : ℚ) else 0) := by
    rw [aB, CW, sum_ite_card, Finset.filter_filter]
    exact Nat.cast_inj.2 (congrArg Finset.card (Finset.filter_congr fun w _ => by tauto))
  rw [e, ← h]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sgw_one, bal_incB_iff]
  by_cases h1 : OnBarred (flat u) ∧ inc hd (flat u) = 0 <;> by_cases h2 : sz szB u = n <;> simp [h1, h2]

/-- The loops' cyclic weight is `c_s(m, 0)`. -/
lemma cw_BA (N m : ℕ) (hm : m ≤ N) : cw incB szB (fun _ : BA N => (1 : ℚ)) m = cs m 0 := by
  rw [← cyc_BA N m hm 0, cw_eq, cyc]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : inc incB u = 0 <;> by_cases h2 : sz szB u = m <;> simp [h1, h2]

/-! ### Irreducible Dyck paths -/

open Classical in
/-- Irreducible Dyck paths of semilength `≤ N`. -/
noncomputable def IDset (N : ℕ) : Finset (List Bool) :=
  ((range (2 * N + 1)).biUnion fun n => AW Bool n).filter (Prim pm)

lemma mem_IDset {N : ℕ} {p : List Bool} : p ∈ IDset N ↔ p.length ≤ 2 * N ∧ Prim pm p := by
  classical
  simp only [IDset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_AW]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨hl, h⟩; exact ⟨⟨p.length, by omega, rfl⟩, h⟩

/-- The class of irreducible Dyck paths of semilength `≤ N`. -/
abbrev ID (N : ℕ) := {p : List Bool // p ∈ IDset N}

/-- Size: the semilength. -/
def szD {N : ℕ} (a : ID N) : ℕ := a.1.length / 2

/-- Increment `0`. -/
def incD {N : ℕ} (_ : ID N) : ℤ := 0

/-- The Dyck path of a word of pieces. -/
def flatD {N : ℕ} (u : List (ID N)) : List Bool := (u.map Subtype.val).flatten

lemma prim_of_mem {N : ℕ} (a : ID N) : Prim pm a.1 := (mem_IDset.1 a.2).2

lemma length_even_of_inc {p : List Bool} (h : inc pm p = 0) : p.length = 2 * p.count true := by
  rw [inc_pm_eq] at h; omega

lemma szD_spec {N : ℕ} (a : ID N) : a.1.length = 2 * szD a := by
  have := length_even_of_inc (prim_of_mem a).2.1
  rw [szD, this]; omega

lemma szD_pos {N : ℕ} (a : ID N) : 1 ≤ szD a := by
  have h := szD_spec a
  have := List.length_pos_of_ne_nil (prim_of_mem a).1
  omega

lemma zp_of_prim {p : List Bool} (h : Prim pm p) : ZP pm p :=
  ⟨h.1, h.2.1, fun k hk hkl => (h.2.2 k hk hkl).ne'⟩

lemma flatD_prim {N : ℕ} (u : List (ID N)) : ∀ p ∈ u.map Subtype.val, Prim pm p := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
  exact prim_of_mem a

lemma length_flatD {N : ℕ} (u : List (ID N)) : (flatD u).length = 2 * sz szD u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [flatD, List.map_cons, List.flatten_cons, List.length_append, sz, List.sum_cons] at ih ⊢
    rw [ih, szD_spec a]; ring

lemma zeros_flatD {N : ℕ} (u : List (ID N)) : zeros pm (flatD u) = u.length := by
  rw [flatD, zeros_flatten _ fun p hp => zp_of_prim (flatD_prim u p hp), List.length_map]

lemma bal_flatD {N : ℕ} (u : List (ID N)) : Bal pm (flatD u) :=
  bal_flatten _ fun p hp => prim_bal (flatD_prim u p hp)

lemma flatD_injective {N : ℕ} : Function.Injective (flatD (N := N)) := by
  intro u u' h
  have := pieces_unique _ _ (flatD_prim u) (flatD_prim u') h
  exact List.map_injective_iff.2 Subtype.val_injective this

lemma exists_flatD {N : ℕ} {P : List Bool} (hl : P.length ≤ 2 * N) (hP : Bal pm P) :
    ∃ u : List (ID N), flatD u = P := by
  obtain ⟨ps, hps, rfl⟩ := exists_pieces _ P rfl hP
  have hmem : ∀ p ∈ ps, p ∈ IDset N := by
    intro p hp
    refine mem_IDset.2 ⟨le_trans ?_ hl, hps p hp⟩
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  refine ⟨ps.attach.map fun p => ⟨p.1, hmem p.1 p.2⟩, ?_⟩
  simp only [flatD, List.map_map]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val ps]
  rfl

lemma inc_incD {N : ℕ} (u : List (ID N)) : inc incD u = 0 := by
  induction u with
  | nil => simp [inc]
  | cons a u ih => rw [inc_cons, ih]; rfl

lemma bal_incD {N : ℕ} (u : List (ID N)) : Bal incD u :=
  ⟨fun k => by rw [inc_incD], inc_incD u⟩

lemma length_le_szD {N : ℕ} : ∀ u : List (ID N), u.length ≤ sz szD u
  | [] => by simp [sz]
  | a :: u => by
    have := length_le_szD u; have := szD_pos a
    simp only [sz, List.map_cons, List.sum_cons, List.length_cons] at *; omega

/-- Words of pieces and Dyck paths, with any weight of the number of pieces. -/
theorem sum_pieces (N n : ℕ) (hn : n ≤ N) (h : ℕ → ℚ) :
    ∑ k ∈ range (n + 1), h k * ∑ u ∈ AW (ID N) k, (if sz szD u = n then (1 : ℚ) else 0) =
      ∑ P ∈ DP (2 * n), h (zeros pm P) := by
  classical
  have hmaps : ∀ P ∈ DP (2 * n), zeros pm P ∈ range (n + 1) := by
    intro P hP
    obtain ⟨hl, hb⟩ := mem_DP.1 hP
    obtain ⟨u, rfl⟩ := exists_flatD (N := N) (by omega) hb
    rw [zeros_flatD, Finset.mem_range, Nat.lt_succ_iff]
    have h1 := length_flatD u
    have h2 := length_le_szD u
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_ite_card]
  conv_rhs => rw [Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.1 hP).2]]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  refine Nat.cast_inj.2 (Finset.card_bij (fun u _ => flatD u) ?_ ?_ ?_)
  · intro u hu
    rw [Finset.mem_filter, mem_AW] at hu
    rw [Finset.mem_filter, mem_DP, length_flatD, hu.2, zeros_flatD, hu.1]
    exact ⟨⟨rfl, bal_flatD u⟩, rfl⟩
  · intro u _ u' _ e; exact flatD_injective e
  · intro P hP
    rw [Finset.mem_filter, mem_DP] at hP
    obtain ⟨u, rfl⟩ := exists_flatD (N := N) (by omega) hP.1.2
    refine ⟨u, ?_, rfl⟩
    rw [Finset.mem_filter, mem_AW, ← zeros_flatD, hP.2]
    refine ⟨rfl, ?_⟩
    have := length_flatD u; omega

lemma Wc_ID (N n : ℕ) (hn : n ≤ N) : Wc incD szD (fun _ : ID N => (1 : ℚ)) n = (DP (2 * n)).card := by
  rw [Wc_eq]
  have h := sum_pieces N n hn (fun _ => 1)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sgw_one]; simp [bal_incD u]

lemma cw_ID (N m : ℕ) (hm : m ≤ N) (hm1 : 1 ≤ m) :
    cw incD szD (fun _ : ID N => (1 : ℚ)) m = ((2 * m).choose m : ℚ) / (2 * m) := by
  rw [cw_eq]
  have h := sum_pieces N m hm (fun k => (k : ℚ)⁻¹)
  have h5 := lemma5_dyck m hm1
  have e : ∑ P ∈ DP (2 * m), ((zeros pm P : ℕ) : ℚ)⁻¹ = ((2 * m).choose m : ℚ) / (2 * m) := by
    rw [← h5, Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : ((2 * m : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at this ⊢; field_simp
  rw [← e, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sgw_one]; simp [inc_incD u]

/-! ### Dyck paths are counted by Catalan numbers -/

lemma DP_succ (n : ℕ) : DP (n + 1) = (splitSet (fun j => DP j) n).image (List.cons true) := by
  ext x
  rw [mem_DP, Finset.mem_image]
  constructor
  · rintro ⟨hl, hb⟩
    cases x with
    | nil => simp at hl
    | cons b y =>
      have hb1 : b = true := by
        have := hb.1 1; cases b
        · simp [inc] at this
        · rfl
      subst hb1
      have hy : inc pm y = -1 := by have := hb.2; rw [inc_cons] at this; simp at this; linarith
      obtain ⟨A, B, hA, rfl⟩ := fp_exists ⟨y.length, by rw [List.take_length, hy]; norm_num⟩
      refine ⟨A ++ false :: B, mem_splitSet.2 ⟨A, B, hA, by simp at hl; omega, ?_, rfl⟩, rfl⟩
      rw [mem_DP]
      simp only [List.length_cons, List.length_append] at hl
      refine ⟨by omega, fun s => ?_, ?_⟩
      · have := hb.1 (A.length + 2 + s)
        rw [show A.length + 2 + s = (A.length + 1 + s) + 1 by omega, List.take_succ_cons, inc_cons,
          inc_take_split hA.2] at this
        simp at this; linarith
      · rw [inc_split hA.2] at hy; linarith
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨A, B, hA, hlA, hB, rfl⟩ := mem_splitSet.1 hy
    obtain ⟨hlB, hbB⟩ := mem_DP.1 hB
    refine ⟨by simp; omega, fun t => ?_, ?_⟩
    · rcases t with _ | t
      · simp [inc]
      · rw [List.take_succ_cons, inc_cons, pm_true]
        by_cases h : t ≤ A.length
        · rw [inc_take_le h]; have := hA.1 t; linarith
        · obtain ⟨s, rfl⟩ : ∃ s, t = A.length + 1 + s := ⟨t - A.length - 1, by omega⟩
          rw [inc_take_split hA.2]; have := hbB.1 s; linarith
    · rw [inc_cons, inc_split hA.2, hbB.2]; simp

lemma card_DP_succ (n : ℕ) : (DP (n + 1)).card = ∑ a ∈ range n, (DP a).card * (DP (n - 1 - a)).card := by
  rw [DP_succ, Finset.card_image_of_injective _ List.cons_injective, card_splitSet]

lemma card_DP_odd (n : ℕ) : (DP (2 * n + 1)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hl, hb⟩ := mem_DP.1 hx
  have := length_even_of_inc hb.2; omega

lemma card_DP_zero : (DP 0).card = 1 := by
  rw [Finset.card_eq_one]; refine ⟨[], ?_⟩
  ext x; rw [mem_DP, Finset.mem_singleton]
  exact ⟨fun h => List.length_eq_zero_iff.1 h.1, by rintro rfl; exact ⟨rfl, bal_nil⟩⟩

lemma sum_range_even_odd (f : ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ range (2 * n + 1), f a = ∑ i ∈ range (n + 1), f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun i => f (2 * i)) (n + 1), Finset.sum_range_succ (fun i => f (2 * i + 1)) n]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring

/-- **Dyck paths of semilength `n` number `C_n`.** -/
theorem card_DP (n : ℕ) : (DP (2 * n)).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [card_DP_zero, catalan_zero]
  · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, card_DP_succ, sum_range_even_odd, catalan_succ',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
    have hodd : ∑ i ∈ range n, (DP (2 * i + 1)).card * (DP (2 * n + 1 - 1 - (2 * i + 1))).card = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [card_DP_odd, zero_mul]
    rw [hodd, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show 2 * n + 1 - 1 - 2 * i = 2 * (n - i) by omega, ih i (by omega), ih (n - i) (by omega)]

lemma cat_eq_catalan (n : ℕ) : cat n = catalan n := by
  rw [cat]
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((n + 1 : ℕ) : ℚ) * catalan n = ((2 * n).choose n : ℚ) := by exact_mod_cast h
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [← h']; push_cast; field_simp

/-! ### Proposition 8 -/

/-- **Proposition 8**: `ā_{0,0}(m) = ∑_j (-1)^j C_j C_{m-j}`. -/
theorem prop8 (m : ℕ) : (aB 0 0 m : ℚ) = ∑ j ∈ range (m + 1), (-1) ^ j * cat j * cat (m - j) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : aB 0 0 0 = 1 := by
      rw [aB, Finset.card_eq_one]; refine ⟨[], ?_⟩
      ext w; simp only [Finset.mem_filter, mem_AW, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun t _ _ => by simp [inc], by simp [inc], by simp [inc]⟩
    rw [this]; simp [cat]
  set N := m
  -- the loops
  set aL : ℕ → ℚ := fun n => Wc incB szB (fun _ : BA N => (1 : ℚ)) n
  set αL : ℕ → ℚ := fun n => cw incB szB (fun _ : BA N => (1 : ℚ)) n
  have hL : Rec aL αL N := (rec_iff _ _ _).2 ⟨by simp [aL, Wc, WK_zero], fun n _ => lemma4i incB _ szB_pos n⟩
  -- Dyck paths and the signed pairs
  set aD : ℕ → ℚ := fun n => Wc incD szD (fun _ : ID N => (1 : ℚ)) n
  set αD : ℕ → ℚ := fun n => cw incD szD (fun _ : ID N => (1 : ℚ)) n
  have hD : Rec aD αD N := (rec_iff _ _ _).2 ⟨by simp [aD, Wc, WK_zero], fun n _ => lemma4i incD _ szD_pos n⟩
  have hP := rec_conv hD (rec_sign hD)
  -- equal cyclic weights
  have hc : ∀ r, 1 ≤ r → r ≤ N → αL r = αD r + (-1) ^ r * αD r := by
    intro r hr1 hrN
    simp only [αL, αD]
    rw [cw_BA N r hrN, cw_ID N r hrN hr1]
    have h6 := lemma6 r hr1 0
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have e : cs r 0 = (if Even ((r : ℤ) - 0) ∧ |(0 : ℤ)| ≤ r then ((2 * r).choose ((r : ℤ) - 0).toNat : ℚ) else 0) / r := by
      rw [← h6]; field_simp
    rw [e]
    simp only [sub_zero, abs_zero, Nat.cast_nonneg, and_true, Int.toNat_natCast]
    rcases Nat.even_or_odd r with he | ho
    · rw [if_pos (by exact_mod_cast he), he.neg_one_pow]; field_simp; ring
    · rw [if_neg (by intro h; exact (Nat.not_even_iff_odd.2 ho) (by exact_mod_cast h)), ho.neg_one_pow]; ring
  have key := rec_unique hL hP hc m le_rfl
  simp only [aL] at key
  rw [← Wc_BA N m le_rfl hm, key]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [aD]
  rw [Wc_ID N _ (by omega), Wc_ID N _ (by omega), card_DP, card_DP, cat_eq_catalan, cat_eq_catalan,
    show m - (m + 1 - 1 - j) = j by omega, show m + 1 - 1 - j = m - j by omega]
  ring

end Slit236
