import LeanProofs.Slit236.Lemma9

/-!
# Stanley's Problems 236–237: the endpoint `(0,1)`, 236(a) and 236(e)

**Closing step** (`closing`): removing the last step of a primitive barred loop of length `m + 1` leaves a walk on the
slit plane of length `m`: it never returns to the origin before its end and never meets `(-k, 0)`, `k > 0`. It ends at
a neighbour of the origin other than the forbidden `(-1, 0)`, and each such walk closes up uniquely. With the
reflection `y ↦ -y` (`aS_reflect`): `P_{m+1} = a_{1,0}(m) + 2 a_{0,1}(m)`.

**236(a)** (`a01_eq_H`): with Corollary 7, Lemma 9, Proposition 8 and the first-return split of `C_{2n+1}`,
`a_{0,1}(2n+1) = H_n = ∑_k C_{2k} C_{2n-2k}`. **236(e)** (`aB00_even`): `ā_{0,0}(2n) = 2 H_n - C_{2n+1}`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

/-! ### The closing step -/

/-- The step back to the origin from a neighbour `(1,0)`, `(0,1)`, `(0,-1)`. -/
def back (w : List Step) : Step :=
  if inc hv w = 1 then .inl false else if inc hv w = -1 then .inl true else .inr false

open Classical in
/-- Walks on the slit plane of length `m` ending at `(1,0)`, `(0,1)` or `(0,-1)`. -/
noncomputable def Ends (m : ℕ) : Finset (List Step) :=
  (AW Step m).filter fun w => OnSlit w ∧ ((inc hd w = 1 ∧ inc hv w = 0) ∨ (inc hd w = 0 ∧ inc hv w = 1) ∨
    (inc hd w = 0 ∧ inc hv w = -1))

lemma take_append_single {w : List Step} {s : Step} {t : ℕ} (ht : t ≤ w.length) : (w ++ [s]).take t = w.take t := by
  rw [List.take_append, show t - w.length = 0 by omega, List.take_zero, List.append_nil]

lemma inc_back_hd {w : List Step} (h : (inc hd w = 1 ∧ inc hv w = 0) ∨ (inc hd w = 0 ∧ inc hv w = 1) ∨
    (inc hd w = 0 ∧ inc hv w = -1)) : Z (w ++ [back w]) := by
  unfold Z back
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    simp [inc_append, inc_cons, inc_nil, h1, h2, hd, hv]
  · rw [if_pos h2]; simp [inc_append, inc_cons, inc_nil, h1, h2, hd, hv]
  · rw [if_neg (by omega), if_pos h2]; simp [inc_append, inc_cons, inc_nil, h1, h2, hd, hv]

/-- **The closing step**: `|Ends m| = P_{m+1}`. -/
lemma card_Ends (m : ℕ) : (Ends m).card = P (m + 1) := by
  classical
  rw [P]
  refine Finset.card_nbij' (fun w => w ++ [back w]) (fun p => p.dropLast) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Ends, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw
    obtain ⟨hl, hs, hend⟩ := hw
    simp only [PLoops, Finset.coe_filter, Set.mem_setOf_eq, mem_AW]
    have hz := inc_back_hd hend
    refine ⟨by simp [hl], fun t ht h0 => ?_, ⟨by simp, hz, fun t ht htl hzt => ?_⟩⟩
    · by_cases htw : t ≤ w.length
      · rw [take_append_single htw] at h0 ⊢
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simp [inc]
        · exact (hs t ht0 htw h0).le
      · rw [List.take_of_length_le (by simp at ht ⊢; omega)] at h0 ⊢
        rw [hz.1]
    · simp only [List.length_append, List.length_singleton] at htl
      rw [take_append_single (by omega)] at hzt
      have := hs t ht (by omega) hzt.2; exact absurd hzt.1 (ne_of_gt this)
  · intro p hp
    simp only [PLoops, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hp
    obtain ⟨hl, hb, hpz⟩ := hp
    obtain ⟨w, s, rfl⟩ : ∃ w s, p = w ++ [s] := ⟨p.dropLast, p.getLast hpz.1, (List.dropLast_append_getLast hpz.1).symm⟩
    simp only [List.dropLast_concat]
    simp only [List.length_append, List.length_singleton] at hl
    simp only [Ends, Finset.coe_filter, Set.mem_setOf_eq, mem_AW]
    have hslit : OnSlit w := by
      intro t ht htw h0
      have hb' := hb t (by simp; omega) (by rw [take_append_single htw]; exact h0)
      rw [take_append_single htw] at hb'
      rcases hb'.lt_or_eq with h | h
      · exact h
      · exfalso
        exact hpz.2.2 t ht (by simp; omega) (by rw [take_append_single htw]; exact ⟨h.symm, h0⟩)
    refine ⟨by omega, hslit, ?_⟩
    have hz := hpz.2.1
    unfold Z at hz
    rw [inc_append, inc_append] at hz
    rcases s with b | b <;> cases b <;> simp only [inc_cons, inc_nil, hd, hv, pm_true, pm_false] at hz
    · right; left; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · right; right; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · left; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · -- the last step is `E`: the walk before it ends at `(-1, 0)`, forbidden
      exfalso
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · rw [List.length_eq_zero_iff.1 h0] at hz; simp [inc] at hz
      · have := hslit w.length hpos le_rfl (by rw [List.take_length]; linarith [hz.2])
        rw [List.take_length] at this
        linarith [hz.1]
  · intro w _; simp
  · intro p hp
    simp only [PLoops, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hp
    obtain ⟨hl, hb, hpz⟩ := hp
    obtain ⟨w, s, rfl⟩ : ∃ w s, p = w ++ [s] := ⟨p.dropLast, p.getLast hpz.1, (List.dropLast_append_getLast hpz.1).symm⟩
    simp only [List.dropLast_concat]
    congr 1
    have hz := hpz.2.1
    unfold Z at hz
    rw [inc_append, inc_append] at hz
    unfold back
    rcases s with b | b <;> cases b <;> simp only [inc_cons, inc_nil, hd, hv, pm_true, pm_false] at hz
    · rw [if_pos (by linarith [hz.2])]
    · rw [if_neg (by linarith [hz.2]), if_pos (by linarith [hz.2])]
    · rw [if_neg (by linarith [hz.2]), if_neg (by linarith [hz.2])]
    · exfalso
      have hw0 : w ≠ [] := by rintro rfl; simp [inc] at hz
      have hb' := hb w.length (by simp) (by rw [take_append_single le_rfl, List.take_length]; linarith [hz.2])
      rw [take_append_single le_rfl, List.take_length] at hb'
      have hne := hpz.2.2 w.length (List.length_pos_of_ne_nil hw0) (by simp)
      rw [take_append_single le_rfl, List.take_length] at hne
      linarith [hz.1]

/-- Vertical reflection of a step. -/
def flipV : Step → Step
  | .inl b => .inl (!b)
  | .inr b => .inr b

lemma inc_hv_flipV (w : List Step) : inc hv (w.map flipV) = -inc hv w := by
  induction w with
  | nil => simp [inc]
  | cons x w ih => rcases x with b | b <;> [cases b; skip] <;> simp [inc_cons, ih, flipV, hv] <;> ring

lemma inc_hd_flipV (w : List Step) : inc hd (w.map flipV) = inc hd w := by
  induction w with
  | nil => simp [inc]
  | cons x w ih => rcases x with b | b <;> simp [inc_cons, ih, flipV, hd]

lemma flipV_flipV (w : List Step) : (w.map flipV).map flipV = w := by
  rw [List.map_map]; conv_rhs => rw [← List.map_id w]
  congr 1; funext x; rcases x with b | b <;> simp [flipV]

lemma onSlit_flipV (w : List Step) : OnSlit (w.map flipV) ↔ OnSlit w := by
  unfold OnSlit
  simp only [List.length_map, ← List.map_take, inc_hv_flipV, inc_hd_flipV, neg_eq_zero]

/-- **Reflection `y ↦ -y`.** -/
lemma aS_reflect (i j : ℤ) (n : ℕ) : aS i (-j) n = aS i j n := by
  classical
  unfold aS
  refine Finset.card_nbij' (fun w => w.map flipV) (fun w => w.map flipV) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw ⊢
    exact ⟨by simp [hw.1], by rw [onSlit_flipV]; exact hw.2.1, by rw [inc_hd_flipV]; exact hw.2.2.1,
      by rw [inc_hv_flipV, hw.2.2.2, neg_neg]⟩
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw ⊢
    exact ⟨by simp [hw.1], by rw [onSlit_flipV]; exact hw.2.1, by rw [inc_hd_flipV]; exact hw.2.2.1,
      by rw [inc_hv_flipV, hw.2.2.2]⟩
  · intro w _; exact flipV_flipV w
  · intro w _; exact flipV_flipV w

/-- **`P_{m+1} = a_{1,0}(m) + 2 a_{0,1}(m)`.** -/
theorem closing (m : ℕ) : P (m + 1) = aS 1 0 m + 2 * aS 0 1 m := by
  classical
  rw [← card_Ends]
  have e : Ends m = ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = 1 ∧ inc hv w = 0) ∪
      (((AW Step m).filter fun w => OnSlit w ∧ inc hd w = 0 ∧ inc hv w = 1) ∪
        ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = 0 ∧ inc hv w = -1)) := by
    ext w; simp only [Ends, Finset.mem_union, Finset.mem_filter]; tauto
  rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · have h1 : ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = 1 ∧ inc hv w = 0).card = aS 1 0 m := rfl
    have h2 : ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = 0 ∧ inc hv w = 1).card = aS 0 1 m := rfl
    have h3 : ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = 0 ∧ inc hv w = -1).card = aS 0 (-1) m := rfl
    rw [h1, h2, h3, aS_reflect]; ring
  · exact Finset.disjoint_filter.2 fun w _ h1 h2 => by omega
  · rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.2 fun w _ h1 h2 => by omega, Finset.disjoint_filter.2 fun w _ h1 h2 => by omega⟩

/-! ### 236(a) and 236(e) -/

/-- `H_n = ∑_k C_{2k} C_{2n-2k}`. -/
noncomputable def Hc (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), cat (2 * k) * cat (2 * n - 2 * k)

/-- `K_n = ∑_k C_{2k+1} C_{2n-2k-1}`. -/
noncomputable def Kc (n : ℕ) : ℚ := ∑ k ∈ range n, cat (2 * k + 1) * cat (2 * n - 2 * k - 1)

lemma sum_even_odd_q (f : ℕ → ℚ) (n : ℕ) :
    ∑ a ∈ range (2 * n + 1), f a = ∑ i ∈ range (n + 1), f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun i => f (2 * i)) (n + 1), Finset.sum_range_succ (fun i => f (2 * i + 1)) n]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring

/-- **First return**: `C_{2n+1} = H_n + K_n`. -/
lemma cat_odd_split (n : ℕ) : cat (2 * n + 1) = Hc n + Kc n := by
  rw [cat_eq_catalan, catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
  push_cast
  rw [sum_even_odd_q (fun j => (catalan j : ℚ) * catalan (2 * n - j)) n, Hc, Kc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_; rw [cat_eq_catalan, cat_eq_catalan]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [cat_eq_catalan, cat_eq_catalan, show 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 by omega]

/-- **Proposition 8 split by parity**: `L_{2n} = H_n - K_n`. -/
lemma L_even_split (n : ℕ) : (aB 0 0 (2 * n) : ℚ) = Hc n - Kc n := by
  rw [prop8, sum_even_odd_q (fun j => (-1 : ℚ) ^ j * cat j * cat (2 * n - j)) n, Hc, Kc, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_; rw [pow_mul]; simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [pow_succ, pow_mul, show 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 by omega]; simp

/-- **236(a)**: `a_{0,1}(2n+1) = H_n = ∑_k C_{2k} C_{2n-2k}`. -/
theorem a01_eq_H (n : ℕ) : (aS 0 1 (2 * n + 1) : ℚ) = Hc n := by
  have hc := closing (2 * n + 1)
  have h9 := lemma9 (n + 1) (by omega)
  have h7 := cor7 (2 * n + 1) (by omega)
  rw [if_pos ⟨n, rfl⟩] at h7
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega,
    show 2 * n + 1 + 1 - 2 = 2 * n by omega, hc] at h9
  push_cast at h9
  have hL := L_even_split n
  have hC := cat_odd_split n
  rw [← cat_eq_catalan] at h9
  linarith

/-- **236(e)**: `ā_{0,0}(2n) = 2 H_n - C_{2n+1}`. -/
theorem aB00_even (n : ℕ) : (aB 0 0 (2 * n) : ℚ) = 2 * Hc n - cat (2 * n + 1) := by
  rw [L_even_split, cat_odd_split]; ring

end Slit236
