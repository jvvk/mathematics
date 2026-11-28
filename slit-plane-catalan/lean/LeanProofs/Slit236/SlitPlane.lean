import LeanProofs.Slit236.Atoms
import LeanProofs.Slit236.Lemma4ii

/-!
# Stanley's Problems 236–237: the slit plane, and Corollary 7 (236(b))

A square walk from the origin lives on the slit plane if after the start it never visits a point `(-k, 0)`, `k ≥ 0`
(`OnSlit`), and on the barred slit plane if it never visits `(-k, 0)`, `k > 0` (`OnBarred`). `aS i j n` and `aB i j n`
count such walks of length `n` ending at `(i, j)`.

The visits of a word of atoms to the axis are its atom boundaries, at abscissa the partial increments (the note's
Figure 1): **`onSlit_flat`** and **`onBarred_flat`**, the walk is on the slit plane (barred slit plane) exactly when
the partial increments are `> 0` (`≥ 0`).

**Corollary 7**: a word of increment `1` has exactly one rotation with positive partial increments (`card_pos_rot`,
start after the last minimum), so `a_{1,0}(m) = c_s(m, 1)` (`aS_one_eq_cs`), which is `C_m` for odd `m` and `0` for
even `m` (`cor7`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

/-- On the slit plane: after the start, no visit to `(-k, 0)` with `k ≥ 0`. -/
def OnSlit (w : List Step) : Prop :=
  ∀ t, 0 < t → t ≤ w.length → inc hv (w.take t) = 0 → 0 < inc hd (w.take t)

/-- On the barred slit plane: no visit to `(-k, 0)` with `k > 0`. -/
def OnBarred (w : List Step) : Prop :=
  ∀ t, t ≤ w.length → inc hv (w.take t) = 0 → 0 ≤ inc hd (w.take t)

open Classical in
/-- `a_{i,j}(n)`: walks of length `n` on the slit plane ending at `(i, j)`. -/
noncomputable def aS (i j : ℤ) (n : ℕ) : ℕ :=
  ((AW Step n).filter fun w => OnSlit w ∧ inc hd w = i ∧ inc hv w = j).card

open Classical in
/-- `ā_{i,j}(n)`: walks of length `n` on the barred slit plane ending at `(i, j)`. -/
noncomputable def aB (i j : ℤ) (n : ℕ) : ℕ :=
  ((AW Step n).filter fun w => OnBarred w ∧ inc hd w = i ∧ inc hv w = j).card

/-! ### Axis visits are atom boundaries -/

lemma take_append_add {α : Type*} (a r : List α) (t : ℕ) : (a ++ r).take (a.length + t) = a ++ r.take t := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

lemma axis_flat {N : ℕ} (C : ℤ → Prop) : ∀ (v : List (BA N)) (x0 : ℤ),
    (∀ t, 0 < t → t ≤ (flat v).length → inc hv ((flat v).take t) = 0 → C (x0 + inc hd ((flat v).take t))) ↔
      (∀ k, 0 < k → k ≤ v.length → C (x0 + inc incB (v.take k)))
  | [], x0 => by
    simp only [flat, List.map_nil, List.flatten_nil, List.length_nil]
    exact ⟨fun _ k hk hkl => (by omega : False).elim, fun _ t ht htl => (by omega : False).elim⟩
  | a :: v, x0 => by
    have ha := zp_of_mem a
    have hL : 0 < a.1.length := List.length_pos_of_ne_nil ha.1
    have hfl : flat (a :: v) = a.1 ++ flat v := rfl
    have ih := axis_flat C v (x0 + incB a)
    rw [hfl]
    constructor
    · intro H k hk hkl
      rcases k with _ | k
      · omega
      · rw [List.take_succ_cons, inc_cons]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · have := H a.1.length hL (by simp) (by rw [List.take_left' rfl]; exact ha.2.1)
          rw [List.take_left' rfl] at this
          rw [List.take_zero, inc_nil, add_zero]; exact this
        · have := ih.1 (fun t ht htl h0 => by
            have h := H (a.1.length + t) (by omega) (by simp; omega)
              (by rw [take_append_add, inc_append, ha.2.1, h0]; ring)
            rw [take_append_add, inc_append] at h
            rw [add_assoc]; exact h) k hk0 (by simp at hkl; omega)
          rw [← add_assoc]; exact this
    · intro R t ht htl h0
      by_cases htL : t ≤ a.1.length
      · rw [List.take_append, show t - a.1.length = 0 by omega, List.take_zero, List.append_nil] at h0 ⊢
        have htL' : t = a.1.length := by
          by_contra hne; exact ha.2.2 t ht (by omega) h0
        subst htL'
        rw [List.take_length]
        have := R 1 (by omega) (by simp)
        rw [List.take_succ_cons, List.take_zero, inc_cons, inc_nil, add_zero] at this; exact this
      · obtain ⟨t', rfl⟩ : ∃ t', t = a.1.length + t' := ⟨t - a.1.length, by omega⟩
        rw [take_append_add, inc_append, ha.2.1, zero_add] at h0
        rw [take_append_add, inc_append, ← add_assoc]
        refine ih.2 (fun k hk hkl => ?_) t' (by omega) (by simp at htl; omega) h0
        have := R (k + 1) (by omega) (by simp; omega)
        rw [List.take_succ_cons, inc_cons, ← add_assoc] at this; exact this

lemma take_flat_length {N : ℕ} (v : List (BA N)) : (flat v).take (flat v).length = flat v := List.take_length

/-- **On the slit plane = positive partial increments.** -/
theorem onSlit_flat {N : ℕ} (v : List (BA N)) : OnSlit (flat v) ↔ PosA incB v := by
  have h := axis_flat (fun x => 0 < x) v 0
  simp only [zero_add] at h
  exact h

/-- **On the barred slit plane = partial increments `≥ 0`.** -/
theorem onBarred_flat {N : ℕ} (v : List (BA N)) : OnBarred (flat v) ↔ ∀ k, 0 ≤ inc incB (v.take k) := by
  have h := axis_flat (fun x => 0 ≤ x) v 0
  simp only [zero_add] at h
  constructor
  · intro H k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [inc]
    · by_cases hkl : k ≤ v.length
      · exact h.1 (fun t ht htl h0 => H t htl h0) k hk hkl
      · rw [List.take_of_length_le (by omega)]
        rcases Nat.eq_zero_or_pos v.length with h0 | h0
        · rw [List.length_eq_zero_iff.1 h0]; simp [inc]
        · have := h.1 (fun t ht htl h0 => H t htl h0) v.length h0 le_rfl
          rwa [List.take_length] at this
  · intro H t htl h0
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [inc]
    · exact h.2 (fun k _ _ => H k) t ht htl h0

/-! ### Walks and words of atoms -/

/-- Unweighted version of `sum_atoms`. -/
theorem sum_atoms_one (N m : ℕ) (hm : m ≤ N) (hm1 : 1 ≤ m) (g : List Step → ℚ) :
    ∑ k ∈ range (m + 1), ∑ u ∈ AW (BA N) k, (if sz szB u = m then g (flat u) else 0) =
      ∑ w ∈ CW hv m, g w := by
  have h := sum_atoms N m hm (fun w => g w * zeros hv w)
  have hR : ∑ w ∈ CW hv m, g w * zeros hv w / zeros hv w = ∑ w ∈ CW hv m, g w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hz : (zeros hv w : ℚ) ≠ 0 := by
      have : 0 < zeros hv w := by
        unfold zeros
        refine Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, by simp [inc]⟩⟩
        rw [(mem_CW.1 hw).1]; omega
      exact_mod_cast this.ne'
    field_simp
  rw [hR] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [sum_AW_zero, sum_AW_zero]
    rw [if_neg (by simp [sz]; omega), if_neg (by simp [sz]; omega)]; simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [zeros_flat, mem_AW.1 hu]
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    split_ifs
    · field_simp
    · simp

/-! ### One positive rotation (Corollary 7) -/

section Rot

variable {γ : Type*} (f : γ → ℤ)

lemma inc_take_rotate_any {x : List γ} {r t : ℕ} (hr : r < x.length) (ht : t ≤ x.length) :
    inc f ((x.rotate r).take t) = if r + t ≤ x.length then inc f (x.take (r + t)) - inc f (x.take r)
      else inc f (x.take (r + t - x.length)) + inc f x - inc f (x.take r) := by
  set n := x.length
  rw [List.rotate_eq_drop_append_take hr.le, List.take_append, List.length_drop]
  have hsplit : inc f x = inc f (x.take r) + inc f (x.drop r) := by
    rw [← inc_append, List.take_append_drop]
  split_ifs with h
  · rw [show t - (n - r) = 0 by omega, List.take_zero, List.append_nil, List.take_add, inc_append]; ring
  · rw [List.take_of_length_le (by rw [List.length_drop]; omega), List.take_take, min_eq_left (by omega),
      inc_append, show t - (n - r) = r + t - n by omega]
    linarith

variable {f}

/-- The rotation at `r` has positive partial increments iff `r` is the last minimum of the running increment. -/
lemma pos_rotate_iff {x : List γ} (hx : inc f x = 1) {r : ℕ} (hr : r < x.length) :
    (∀ i, 0 < i → i ≤ x.length → 0 < inc f ((x.rotate r).take i)) ↔
      (∀ s ≤ r, inc f (x.take r) ≤ inc f (x.take s)) ∧
        ∀ s, r < s → s < x.length → inc f (x.take r) < inc f (x.take s) := by
  set n := x.length
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s hs1 hs2 => ?_⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs0
      · have := h (n - r) (by omega) (by omega)
        rw [inc_take_rotate_any f hr (by omega), if_pos (by omega), show r + (n - r) = n by omega,
          List.take_length, hx] at this
        simp only [List.take_zero, inc_nil]; omega
      · have := h (n - r + s) (by omega) (by omega)
        rw [inc_take_rotate_any f hr (by omega), if_neg (by omega), show r + (n - r + s) - n = s by omega, hx]
          at this
        omega
    · have := h (s - r) (by omega) (by omega)
      rw [inc_take_rotate_any f hr (by omega), if_pos (by omega), show r + (s - r) = s by omega] at this
      omega
  · rintro ⟨h1, h2⟩ i hi hil
    rw [inc_take_rotate_any f hr hil]
    split_ifs with h
    · rcases Nat.lt_or_ge (r + i) n with h' | h'
      · have := h2 (r + i) (by omega) h'; omega
      · have e : r + i = n := by omega
        have := h1 0 (by omega)
        rw [e, List.take_length, hx]
        simp only [List.take_zero, inc_nil] at this; omega
    · have := h1 (r + i - x.length) (by omega)
      rw [hx]; omega

open Classical in
/-- **A word of increment `1` has exactly one rotation with positive partial increments.** -/
lemma card_pos_rot {x : List γ} (hx : inc f x = 1) :
    ((range x.length).filter fun r => ∀ i, 0 < i → i ≤ x.length → 0 < inc f ((x.rotate r).take i)).card = 1 := by
  classical
  set n := x.length
  have hn : 0 < n := by
    by_contra h
    rw [List.length_eq_zero_iff.1 (by omega : x.length = 0)] at hx; simp [inc] at hx
  have hne : ((range n).image fun t => inc f (x.take t)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)⟩
  set M := ((range n).image fun t => inc f (x.take t)).min' hne
  have hMle : ∀ s < n, M ≤ inc f (x.take s) := fun s hs =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hs))
  set T := (range n).filter fun t => inc f (x.take t) = M
  have hT : T.Nonempty := by
    obtain ⟨s0, hs0, h⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
    exact ⟨s0, Finset.mem_filter.2 ⟨hs0, h⟩⟩
  set r := T.max' hT
  have hrT := Finset.max'_mem T hT
  rw [Finset.mem_filter, Finset.mem_range] at hrT
  rw [Finset.card_eq_one]
  refine ⟨r, ?_⟩
  ext q
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hgood⟩
    obtain ⟨g1, g2⟩ := (pos_rotate_iff hx hq).1 hgood
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := g2 r h hrT.1; rw [hrT.2] at this; linarith [hMle q hq]
    · have := g1 r h.le; rw [hrT.2] at this
      have hqM : inc f (x.take q) = M := le_antisymm this (hMle q hq)
      have := Finset.le_max' T q (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hqM⟩)
      omega
  · rintro rfl
    refine ⟨hrT.1, (pos_rotate_iff hx hrT.1).2 ⟨fun s hs => ?_, fun s hs1 hs2 => ?_⟩⟩
    · rw [hrT.2]; exact hMle s (by omega)
    · rw [hrT.2]
      rcases (hMle s hs2).lt_or_eq with h | h
      · exact h
      · have := Finset.le_max' T s (Finset.mem_filter.2 ⟨Finset.mem_range.2 hs2, h.symm⟩)
        omega

end Rot

lemma sz_rotate {N : ℕ} (u : List (BA N)) (r : ℕ) : sz szB (u.rotate r) = sz szB u := by
  simp only [sz, List.map_rotate]; exact (List.rotate_perm _ r).sum_eq

open Classical in
/-- Words of `k ≥ 1` atoms of increment `1`: `k` times as many as those with positive partial increments. -/
lemma card_inc_one {N : ℕ} (k m : ℕ) (hk : 1 ≤ k) :
    ((AW (BA N) k).filter fun u => sz szB u = m ∧ inc incB u = 1).card =
      k * ((AW (BA N) k).filter fun u => sz szB u = m ∧ inc incB u = 1 ∧ PosA incB u).card := by
  classical
  set X := (AW (BA N) k).filter fun u => sz szB u = m ∧ inc incB u = 1
  set Y := (AW (BA N) k).filter fun u => sz szB u = m ∧ inc incB u = 1 ∧ PosA incB u
  have h1 : ∑ u ∈ X, ((range k).filter fun r => PosA incB (u.rotate r)).card = X.card := by
    rw [Finset.card_eq_sum_ones X]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hl, -, hi⟩ := by simpa [X, mem_AW] using hu
    have := card_pos_rot (f := incB) hi
    rw [hl] at this
    convert this using 3
    simp [PosA, List.length_rotate, hl]
  have h2 : ∑ u ∈ X, ((range k).filter fun r => PosA incB (u.rotate r)).card = Y.card * k := by
    rw [← Finset.card_sigma, ← Finset.card_range k, ← Finset.card_product, Finset.card_range]
    refine Finset.card_nbij' (fun p => (p.1.rotate p.2, p.2)) (fun q => ⟨q.1.rotate (k - q.2), q.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨u, r⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        X, mem_AW] at hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Y, Finset.mem_filter, mem_AW]
      exact ⟨⟨by rw [List.length_rotate, hp.1.1], by rw [sz_rotate, hp.1.2.1],
        by rw [inc_rotate_gen, hp.1.2.2], hp.2.2⟩, hp.2.1⟩
    · rintro ⟨y, r⟩ hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Y, Finset.mem_filter,
        mem_AW] at hq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, X,
        mem_AW]
      obtain ⟨⟨hl, hs, hi, hp⟩, hr⟩ := hq
      refine ⟨⟨by rw [List.length_rotate, hl], by rw [sz_rotate, hs], by rw [inc_rotate_gen, hi]⟩, hr, ?_⟩
      rw [List.rotate_rotate, show k - r + r = y.length by omega, List.rotate_length]; exact hp
    · rintro ⟨u, r⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        X, mem_AW] at hp
      simp only [List.rotate_rotate, show r + (k - r) = u.length by omega, List.rotate_length]
    · rintro ⟨y, r⟩ hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Y, Finset.mem_filter,
        mem_AW] at hq
      simp only [List.rotate_rotate, show k - r + r = y.length by omega, List.rotate_length]
  rw [← h1, h2, mul_comm]

/-- **`a_{1,0}(m) = c_s(m, 1)`.** -/
theorem aS_one_eq_cs (m : ℕ) (hm : 1 ≤ m) : (aS 1 0 m : ℚ) = cs m 1 := by
  classical
  rw [← cyc_BA m m le_rfl, cyc]
  have hw : (aS 1 0 m : ℚ) = ∑ w ∈ CW hv m, (if OnSlit w ∧ inc hd w = 1 then (1 : ℚ) else 0) := by
    rw [aS, CW, sum_ite_card, Finset.filter_filter]
    exact Nat.cast_inj.2 (congrArg Finset.card (Finset.filter_congr fun w _ => by tauto))
  rw [hw, ← sum_atoms_one m m le_rfl hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [sum_AW_zero, sum_AW_zero]; simp [sz]; omega
  · have hc := card_inc_one (N := m) k m hk
    have e1 : ∑ u ∈ AW (BA m) k, (if sz szB u = m then
        (if OnSlit (flat u) ∧ inc hd (flat u) = 1 then (1 : ℚ) else 0) else 0) =
        (((AW (BA m) k).filter fun u => sz szB u = m ∧ inc incB u = 1 ∧ PosA incB u).card : ℚ) := by
      rw [← sum_ite_card]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [onSlit_flat, ← inc_flat]
      by_cases h1 : sz szB u = m <;> by_cases h2 : PosA incB u <;> by_cases h3 : inc incB u = 1 <;>
        simp [h1, h2, h3]
    have e2 : ∑ u ∈ AW (BA m) k, (if sz szB u = m ∧ inc incB u = 1 then sgw (fun _ => (1 : ℚ)) u else 0) =
        (((AW (BA m) k).filter fun u => sz szB u = m ∧ inc incB u = 1).card : ℚ) := by
      rw [← sum_ite_card]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sgw, List.map_const', List.prod_replicate, one_pow]
    rw [e1, e2, hc]
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast; field_simp

/-- **Corollary 7 (236(b))**: `a_{1,0}(m) = C_m` for odd `m` and `0` for even `m ≥ 2`. -/
theorem cor7 (m : ℕ) (hm : 1 ≤ m) : (aS 1 0 m : ℚ) = if Odd m then cat m else 0 := by
  rw [aS_one_eq_cs m hm]
  split_ifs with h
  · exact cs_one m h
  · have h6 := lemma6 m hm 1
    rw [if_neg (by
      rintro ⟨he, -⟩
      have hz : Odd (m : ℤ) := by rcases he with ⟨j, hj⟩; exact ⟨j, by omega⟩
      exact h (Int.odd_coe_nat m |>.1 hz))] at h6
    have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact (mul_eq_zero.1 h6).resolve_left this

end Slit236
