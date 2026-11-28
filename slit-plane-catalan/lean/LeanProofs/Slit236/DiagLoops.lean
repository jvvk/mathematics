import LeanProofs.Slit236.Diag

/-!
# Stanley's Problems 236–237: primitive diagonal loops and the identity behind 237(b)

As in Lemma 9: barred diagonal loops are sequences of primitive ones (`dcard_loop_succ`), so `L^d Q^d = 1`. By 237(e)
`L^d = ∑ 4^n C_n X^{2n}`, which is the series `Qs` of Shapiro's identity, and `Qs (1 - 4X^2 Qs) = 1`; so
`Q^d = 1 - 4X^2 Qs` and `P^d_{2n+2} = 4^{n+1} C_n` (`Pd_even`), the number of irreducible Dyck paths with four-coloured
up-steps. Removing the last step of a primitive loop leaves a walk on the slit plane ending at one of the four
diagonal neighbours of the origin, all allowed (`dclosing`), so **`b11_plus_bm11`**:
`b_{1,1}(2n+1) + b_{-1,1}(2n+1) = 2·4^n C_n`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset PowerSeries

/-- Back at the origin. -/
def DZ (w : List DStep) : Prop := inc dh w = 0 ∧ inc dv w = 0

/-- A primitive loop (without the barred condition). -/
def dPrimZ (p : List DStep) : Prop := p ≠ [] ∧ DZ p ∧ ∀ t, 0 < t → t < p.length → ¬ DZ (p.take t)

lemma dz_append {p r : List DStep} (hp : DZ p) : DZ (p ++ r) ↔ DZ r := by
  unfold DZ; rw [inc_append, inc_append, hp.1, hp.2, zero_add, zero_add]

lemma dprimZ_prefix {p p' r r' : List DStep} (hp : dPrimZ p) (hp' : dPrimZ p') (e : p ++ r = p' ++ r') : p = p' := by
  have key : ∀ {a b c d : List DStep}, dPrimZ a → dPrimZ b → a ++ c = b ++ d → ¬ a.length < b.length := by
    intro a b c d ha hb e hlt
    have h1 : (a ++ c).take a.length = a := by simp
    have h2 : (b ++ d).take a.length = b.take a.length := List.take_append_of_le_length hlt.le
    rw [e, h2] at h1
    exact hb.2.2 a.length (List.length_pos_of_ne_nil ha.1) hlt (by rw [h1]; exact ha.2.1)
  have hl : p.length = p'.length := by
    have := key hp hp' e; have := key hp' hp e.symm; omega
  exact (List.append_inj e hl).1

lemma dexists_first_return {w : List DStep} (hw : DZ w) (hne : w ≠ []) :
    ∃ p r, dPrimZ p ∧ DZ r ∧ w = p ++ r := by
  classical
  have hex : ∃ k, 0 < k ∧ DZ (w.take k) := ⟨w.length, List.length_pos_of_ne_nil hne, by rw [List.take_length]; exact hw⟩
  set k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkle : k ≤ w.length := Nat.find_min' hex ⟨List.length_pos_of_ne_nil hne, by rw [List.take_length]; exact hw⟩
  refine ⟨w.take k, w.drop k, ⟨?_, hk.2, fun j hj hjk => ?_⟩, ?_, (List.take_append_drop k w).symm⟩
  · intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> [omega; exact hne h]
  · rw [List.length_take] at hjk
    rw [List.take_take, min_eq_left (by omega)]
    exact fun h => Nat.find_min hex (show j < k by omega) ⟨hj, h⟩
  · have := hw; rw [← List.take_append_drop k w] at this; exact (dz_append hk.2).1 this

lemma donBarred_append {p r : List DStep} (hp : DZ p) : GOnBarred dv dh (p ++ r) ↔ GOnBarred dv dh p ∧ GOnBarred dv dh r := by
  constructor
  · intro h
    refine ⟨fun t ht h0 => ?_, fun t ht h0 => ?_⟩
    · have := h t (by simp; omega) (by rw [inc_take_le' ht]; exact h0)
      rwa [inc_take_le' ht] at this
    · have := h (p.length + t) (by simp; omega) (by rw [take_append_add, inc_append, hp.2, h0]; ring)
      rwa [take_append_add, inc_append, hp.1, zero_add] at this
  · rintro ⟨h1, h2⟩ t ht h0
    by_cases htp : t ≤ p.length
    · rw [inc_take_le' htp] at h0 ⊢; exact h1 t htp h0
    · obtain ⟨t', rfl⟩ : ∃ t', t = p.length + t' := ⟨t - p.length, by omega⟩
      rw [take_append_add, inc_append, hp.2, zero_add] at h0
      rw [take_append_add, inc_append, hp.1, zero_add]
      exact h2 t' (by simp at ht; omega) h0
where
  inc_take_le' {t : ℕ} (ht : t ≤ p.length) : (p ++ r).take t = p.take t := by
    rw [List.take_append, show t - p.length = 0 by omega, List.take_zero, List.append_nil]

open Classical in
/-- Barred loops of length `m`. -/
noncomputable def dLoops (m : ℕ) : Finset (List DStep) := (AW DStep m).filter fun w => GOnBarred dv dh w ∧ DZ w

open Classical in
/-- Primitive barred loops of length `m`. -/
noncomputable def dPLoops (m : ℕ) : Finset (List DStep) := (AW DStep m).filter fun w => GOnBarred dv dh w ∧ dPrimZ w

/-- `P_m`. -/
noncomputable def Pd (m : ℕ) : ℕ := (dPLoops m).card

lemma dcard_Loops (m : ℕ) : (dLoops m).card = bB 0 0 m := by
  classical
  rw [dLoops, bB]
  exact congrArg Finset.card (Finset.filter_congr fun w _ => by unfold DZ; tauto)

/-- **Detaching the first primitive loop**: `L_m = ∑_b P_{b+1} L_{m-1-b}` for `m ≥ 1`. -/
lemma dcard_loop_succ (m : ℕ) (hm : 1 ≤ m) :
    (dLoops m).card = ∑ b ∈ range m, (dPLoops (b + 1)).card * (dLoops (m - 1 - b)).card := by
  classical
  set S := (range m).sigma fun b => dPLoops (b + 1) ×ˢ dLoops (m - 1 - b)
  have hS : S.card = ∑ b ∈ range m, (dPLoops (b + 1)).card * (dLoops (m - 1 - b)).card := by
    rw [Finset.card_sigma]; simp only [Finset.card_product]
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, List DStep × List DStep) => x.2.1 ++ x.2.2) S := by
    rintro ⟨b, ⟨p, r⟩⟩ hx ⟨b', ⟨p', r'⟩⟩ hx' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio, Finset.coe_product,
      Set.mem_prod, Finset.mem_coe, dPLoops, dLoops, Finset.mem_filter, mem_AW, S] at hx hx' e
    have hpp := dprimZ_prefix hx.2.1.2.2 hx'.2.1.2.2 e
    subst hpp
    have hrr := List.append_cancel_left e
    subst hrr
    have : b = b' := by omega
    subst this; rfl
  rw [← hS, ← Finset.card_image_of_injOn hinj]
  congr 1
  ext w
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, S, dLoops, dPLoops,
    Finset.mem_filter, mem_AW]
  constructor
  · rintro ⟨hl, hb, hz⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := dexists_first_return hz (by rintro rfl; simp at hl; omega)
    rw [donBarred_append hp.2.1] at hb
    have hpl := List.length_pos_of_ne_nil hp.1
    simp only [List.length_append] at hl
    exact ⟨⟨p.length - 1, ⟨p, r⟩⟩, ⟨(show p.length - 1 < m by omega), ⟨⟨(show p.length = p.length - 1 + 1 by omega),
      hb.1, hp⟩, ⟨(show r.length = m - 1 - (p.length - 1) by omega), hb.2, hr⟩⟩⟩, rfl⟩
  · rintro ⟨⟨b, ⟨p, r⟩⟩, ⟨hb, ⟨hpl, hpb, hp⟩, ⟨hrl, hrb, hr⟩⟩, rfl⟩
    simp only at hb hpl hrl hpb hp hrb hr ⊢
    exact ⟨by rw [List.length_append]; omega, (donBarred_append hp.2.1).2 ⟨hpb, hrb⟩, (dz_append hp.2.1).2 hr⟩


lemma dloop_even {w : List DStep} (hz : DZ w) : Even w.length := by
  have hv := hz.2
  rw [inc_dv, inc_pm_eq, List.length_map] at hv
  exact ⟨(w.map Prod.snd).count true, by omega⟩

/-! ### The series -/

/-- Barred diagonal loops by length. -/
noncomputable def Ldser : PowerSeries ℚ := mk fun n => ((dLoops n).card : ℚ)

/-- The empty object (`+`) and the primitive diagonal loops (`-`). -/
noncomputable def Qdser : PowerSeries ℚ := mk fun n => if n = 0 then 1 else -((dPLoops n).card : ℚ)

/-- **237(e) as a series**: `L^d = Qs`. -/
lemma Ld_eq : Ldser = Qs := by
  classical
  ext L
  rw [Ldser, coeff_mk, dcard_Loops, coeff_Q]
  rcases Nat.even_or_odd L with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul, bB00, if_pos ⟨n, by ring⟩, show 2 * n / 2 = n by omega, cat_eq_catalan]
  · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩)]
    have : bB 0 0 (2 * n + 1) = 0 := by
      rw [← dcard_Loops, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [dLoops, Finset.mem_filter, mem_AW] at hw
      have := dloop_even hw.2.2
      rw [hw.1] at this
      exact (Nat.not_even_iff_odd.2 ⟨n, rfl⟩) this
    rw [this]; simp

/-- **`L^d Q^d = 1`** (first primitive loop). -/
lemma LQd : Ldser * Qdser = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Ldser * coeff j Qdser), coeff_one]
  simp only [Ldser, Qdser, coeff_mk]
  rcases n with _ | n
  · simp only [Finset.sum_range_one, if_true]
    have : (dLoops 0).card = 1 := by
      classical
      rw [dLoops, Finset.card_eq_one]; refine ⟨[], ?_⟩
      ext w; simp only [Finset.mem_filter, mem_AW, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun t _ _ => by simp [inc], by simp [DZ, inc]⟩
    rw [this]; simp
  · rw [if_neg (Nat.succ_ne_zero n), Finset.sum_range_succ, Nat.sub_self, if_pos rfl, mul_one]
    have hL : ((dLoops (n + 1)).card : ℚ) =
        ∑ b ∈ range (n + 1), ((dPLoops (b + 1)).card : ℚ) * (dLoops (n + 1 - 1 - b)).card := by
      rw [dcard_loop_succ (n + 1) (by omega)]; push_cast; rfl
    have e : ∑ b ∈ range (n + 1), ((dPLoops (b + 1)).card : ℚ) * (dLoops (n + 1 - 1 - b)).card =
        ∑ i ∈ range (n + 1), ((dPLoops (n + 1 - i)).card : ℚ) * (dLoops i).card := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i + 1 = n + 1 - i by omega, show n + 1 - 1 - (n + 1 - 1 - i) = i by omega]
    have e2 : ∑ i ∈ range (n + 1), ((dLoops i).card : ℚ) *
        (if n + 1 - i = 0 then 1 else -((dPLoops (n + 1 - i)).card : ℚ)) =
        -∑ i ∈ range (n + 1), ((dPLoops (n + 1 - i)).card : ℚ) * (dLoops i).card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]; ring
    rw [e2, hL, e]; ring

lemma Qd_eq : Qdser = 1 - 4 * X ^ 2 * Qs := by
  have h1 : Ldser * (1 - 4 * X ^ 2 * Qs) = 1 := by
    rw [Ld_eq]
    have := Q_rel
    calc Qs * (1 - 4 * X ^ 2 * Qs) = Qs - 4 * X ^ 2 * Qs ^ 2 := by ring
      _ = 1 := by nth_rewrite 1 [this]; ring
  calc Qdser = Qdser * (Ldser * (1 - 4 * X ^ 2 * Qs)) := by rw [h1, mul_one]
    _ = (Ldser * Qdser) * (1 - 4 * X ^ 2 * Qs) := by ring
    _ = _ := by rw [LQd, one_mul]

/-- **`P^d_{2n+2} = 4^{n+1} C_n`.** -/
theorem Pd_even (n : ℕ) : (Pd (2 * n + 2) : ℚ) = 4 ^ (n + 1) * cat n := by
  have h := congrArg (coeff (2 * n + 2)) Qd_eq
  rw [Qdser, coeff_mk, if_neg (by omega), map_sub, coeff_one, if_neg (by omega),
    show (4 : PowerSeries ℚ) * X ^ 2 * Qs = C 4 * (X * (X * Qs)) by rw [ps_four]; ring, coeff_C_mul,
    show 2 * n + 2 = 2 * n + 1 + 1 by ring, coeff_succ_X_mul, coeff_succ_X_mul, coeff_Q,
    if_pos ⟨n, by ring⟩, show 2 * n / 2 = n by omega] at h
  rw [Pd, cat_eq_catalan, pow_succ]; linarith

/-! ### The closing step with four neighbours -/

/-- The step back to the origin from a diagonal neighbour. -/
def dback (w : List DStep) : DStep := (decide (inc dh w = -1), decide (inc dv w = -1))

open Classical in
/-- Walks on the slit plane of length `m` ending at a diagonal neighbour of the origin. -/
noncomputable def dEnds (m : ℕ) : Finset (List DStep) :=
  (AW DStep m).filter fun w => GOnSlit dv dh w ∧ (inc dh w = 1 ∨ inc dh w = -1) ∧ (inc dv w = 1 ∨ inc dv w = -1)

lemma dtake_append_single {w : List DStep} {s : DStep} {t : ℕ} (ht : t ≤ w.length) :
    (w ++ [s]).take t = w.take t := by
  rw [List.take_append, show t - w.length = 0 by omega, List.take_zero, List.append_nil]

lemma pm_decide (x : ℤ) (h : x = 1 ∨ x = -1) : pm (decide (x = -1)) = -x := by
  rcases h with rfl | rfl <;> simp

lemma dcard_Ends (m : ℕ) : (dEnds m).card = Pd (m + 1) := by
  classical
  rw [Pd]
  refine Finset.card_nbij' (fun w => w ++ [dback w]) (fun p => p.dropLast) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [dEnds, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw
    obtain ⟨hl, hs, hx, hy⟩ := hw
    simp only [dPLoops, Finset.coe_filter, Set.mem_setOf_eq, mem_AW]
    have hz : DZ (w ++ [dback w]) := by
      unfold DZ dback
      rw [inc_append, inc_append, inc_cons, inc_cons, inc_nil, inc_nil]
      simp only [dh, dv, pm_decide _ hx, pm_decide _ hy]; constructor <;> ring
    refine ⟨by simp [hl], fun t ht h0 => ?_, ⟨by simp, hz, fun t ht htl hzt => ?_⟩⟩
    · by_cases htw : t ≤ w.length
      · rw [dtake_append_single htw] at h0 ⊢
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simp [inc]
        · exact (hs t ht0 htw h0).le
      · rw [List.take_of_length_le (by simp at ht ⊢; omega)] at h0 ⊢
        rw [hz.1]
    · simp only [List.length_append, List.length_singleton] at htl
      rw [dtake_append_single (by omega)] at hzt
      have := hs t ht (by omega) hzt.2; exact absurd hzt.1 (ne_of_gt this)
  · intro p hp
    simp only [dPLoops, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hp
    obtain ⟨hl, hb, hpz⟩ := hp
    obtain ⟨w, s, rfl⟩ : ∃ w s, p = w ++ [s] := ⟨p.dropLast, p.getLast hpz.1, (List.dropLast_append_getLast hpz.1).symm⟩
    simp only [List.dropLast_concat]
    simp only [List.length_append, List.length_singleton] at hl
    simp only [dEnds, Finset.coe_filter, Set.mem_setOf_eq, mem_AW]
    have hslit : GOnSlit dv dh w := by
      intro t ht htw h0
      have hb' := hb t (by simp; omega) (by rw [dtake_append_single htw]; exact h0)
      rw [dtake_append_single htw] at hb'
      rcases hb'.lt_or_eq with h | h
      · exact h
      · exfalso
        exact hpz.2.2 t ht (by simp; omega) (by rw [dtake_append_single htw]; exact ⟨h.symm, h0⟩)
    refine ⟨by omega, hslit, ?_⟩
    have hz := hpz.2.1
    unfold DZ at hz
    rw [inc_append, inc_append, inc_cons, inc_cons, inc_nil, inc_nil] at hz
    obtain ⟨a, b⟩ := s
    simp only [dh, dv] at hz
    constructor
    · cases a <;> simp at hz <;> omega
    · cases b <;> simp at hz <;> omega
  · intro w _; simp
  · intro p hp
    simp only [dPLoops, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hp
    obtain ⟨hl, hb, hpz⟩ := hp
    obtain ⟨w, s, rfl⟩ : ∃ w s, p = w ++ [s] := ⟨p.dropLast, p.getLast hpz.1, (List.dropLast_append_getLast hpz.1).symm⟩
    simp only [List.dropLast_concat]
    congr 1
    have hz := hpz.2.1
    unfold DZ at hz
    rw [inc_append, inc_append, inc_cons, inc_cons, inc_nil, inc_nil] at hz
    obtain ⟨a, b⟩ := s
    simp only [dh, dv] at hz
    unfold dback
    cases a <;> cases b <;> simp at hz ⊢ <;> omega

/-- Vertical reflection of a diagonal step. -/
def dflip (s : DStep) : DStep := (s.1, !s.2)

lemma dreflect (i j : ℤ) (n : ℕ) : bS i (-j) n = bS i j n := by
  classical
  have hv : ∀ w : List DStep, inc dv (w.map dflip) = -inc dv w := by
    intro w; rw [inc_dv, inc_dv, List.map_map, ← inc_map_not, List.map_map]; rfl
  have hh : ∀ w : List DStep, inc dh (w.map dflip) = inc dh w := by
    intro w; rw [inc_dh, inc_dh, List.map_map]; rfl
  have hff : ∀ w : List DStep, (w.map dflip).map dflip = w := by
    intro w; rw [List.map_map]; conv_rhs => rw [← List.map_id w]
    congr 1; funext x; simp [dflip]
  have hsl : ∀ w : List DStep, GOnSlit dv dh (w.map dflip) ↔ GOnSlit dv dh w := by
    intro w; unfold GOnSlit
    simp only [List.length_map, ← List.map_take, hv, hh, neg_eq_zero]
  unfold bS
  refine Finset.card_nbij' (fun w => w.map dflip) (fun w => w.map dflip) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw ⊢
    exact ⟨by simp [hw.1], by rw [hsl]; exact hw.2.1, by rw [hh]; exact hw.2.2.1, by rw [hv, hw.2.2.2, neg_neg]⟩
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw ⊢
    exact ⟨by simp [hw.1], by rw [hsl]; exact hw.2.1, by rw [hh]; exact hw.2.2.1, by rw [hv, hw.2.2.2]⟩
  · intro w _; exact hff w
  · intro w _; exact hff w

/-- **`P^d_{m+1} = 2 b_{1,1}(m) + 2 b_{-1,1}(m)`.** -/
theorem dclosing (m : ℕ) : Pd (m + 1) = 2 * bS 1 1 m + 2 * bS (-1) 1 m := by
  classical
  rw [← dcard_Ends]
  have e : dEnds m = (((AW DStep m).filter fun w => GOnSlit dv dh w ∧ inc dh w = 1 ∧ inc dv w = 1) ∪
      ((AW DStep m).filter fun w => GOnSlit dv dh w ∧ inc dh w = 1 ∧ inc dv w = -1)) ∪
      (((AW DStep m).filter fun w => GOnSlit dv dh w ∧ inc dh w = -1 ∧ inc dv w = 1) ∪
      ((AW DStep m).filter fun w => GOnSlit dv dh w ∧ inc dh w = -1 ∧ inc dv w = -1)) := by
    ext w; simp only [dEnds, Finset.mem_union, Finset.mem_filter]; tauto
  rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · have h1 : ∀ i j : ℤ, ((AW DStep m).filter fun w => GOnSlit dv dh w ∧ inc dh w = i ∧ inc dv w = j).card =
        bS i j m := fun i j => rfl
    rw [h1, h1, h1, h1, dreflect, dreflect]; ring
  · exact Finset.disjoint_filter.2 fun w _ h1 h2 => by omega
  · exact Finset.disjoint_filter.2 fun w _ h1 h2 => by omega
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨Finset.disjoint_filter.2 fun w _ h1 h2 => by omega, Finset.disjoint_filter.2 fun w _ h1 h2 => by omega⟩,
      ⟨Finset.disjoint_filter.2 fun w _ h1 h2 => by omega, Finset.disjoint_filter.2 fun w _ h1 h2 => by omega⟩⟩

/-- **The identity behind 237(b)**: `b_{1,1}(2n+1) + b_{-1,1}(2n+1) = 2·4^n C_n`. -/
theorem b11_plus_bm11 (n : ℕ) : (bS 1 1 (2 * n + 1) : ℚ) + bS (-1) 1 (2 * n + 1) = 2 * 4 ^ n * cat n := by
  have h1 := dclosing (2 * n + 1)
  have h2 := Pd_even n
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring] at h1
  rw [h1] at h2; push_cast at h2
  rw [pow_succ] at h2; linarith

end Slit236
