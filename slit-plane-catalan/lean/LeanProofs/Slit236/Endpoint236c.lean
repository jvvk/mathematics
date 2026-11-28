import LeanProofs.Slit236.Endpoint11

/-!
# Stanley's Problems 236–237: the endpoint `(-1,1)`, 236(c)

* `F m` counts walks on the slit plane of length `m` ending at `(1,0)` that visit `(1,0)` only at the end. Cutting a
  walk ending at `(1,0)` at its first visit there leaves a loop at `(1,0)` which, moved one unit left, is a barred
  loop (`card_T_split`): `T = F · L`.
* With `L J J' = 1` and `T = ½(D - D')` (Corollary 7), `F = ½(J' - J)`, so `F_{2n+1} = C_{2n}` (`F_odd`).
* Shift a walk counted by `F_{2n+1}` one unit left, remove its first step (`N` or `S`) and reverse it: it becomes a
  walk on the slit plane from the origin to `(-1, ±1)` (`card_F_rev`). By symmetry, **`am11`**:
  `a_{-1,1}(2n) = ½ C_{2n}` for `n ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset PowerSeries

/-- At `(1,0)`. -/
def Z1 (w : List Step) : Prop := inc hd w = 1 ∧ inc hv w = 0

open Classical in
/-- Walks on the slit plane ending at `(1,0)`, visiting it only at the end. -/
noncomputable def Fset (m : ℕ) : Finset (List Step) :=
  (AW Step m).filter fun w => OnSlit w ∧ Z1 w ∧ ∀ t, 0 < t → t < m → ¬ Z1 (w.take t)

open Classical in
/-- Walks on the slit plane ending at `(1,0)`. -/
noncomputable def Tset (m : ℕ) : Finset (List Step) := (AW Step m).filter fun w => OnSlit w ∧ Z1 w

lemma card_Tset (m : ℕ) : (Tset m).card = aS 1 0 m := by
  classical
  rw [Tset, aS]; exact congrArg Finset.card (Finset.filter_congr fun w _ => by unfold Z1; tauto)

lemma z1_prefix {p p' r r' : List Step} (hp : p ≠ [] ∧ Z1 p ∧ ∀ t, 0 < t → t < p.length → ¬ Z1 (p.take t))
    (hp' : p' ≠ [] ∧ Z1 p' ∧ ∀ t, 0 < t → t < p'.length → ¬ Z1 (p'.take t)) (e : p ++ r = p' ++ r') : p = p' := by
  have key : ∀ {a b c d : List Step}, (a ≠ [] ∧ Z1 a ∧ ∀ t, 0 < t → t < a.length → ¬ Z1 (a.take t)) →
      (b ≠ [] ∧ Z1 b ∧ ∀ t, 0 < t → t < b.length → ¬ Z1 (b.take t)) → a ++ c = b ++ d → ¬ a.length < b.length := by
    intro a b c d ha hb e hlt
    have h1 : (a ++ c).take a.length = a := by simp
    have h2 : (b ++ d).take a.length = b.take a.length := List.take_append_of_le_length hlt.le
    rw [e, h2] at h1
    exact hb.2.2 a.length (List.length_pos_of_ne_nil ha.1) hlt (by rw [h1]; exact ha.2.1)
  have hl : p.length = p'.length := by
    have := key hp hp' e; have := key hp' hp e.symm; omega
  exact (List.append_inj e hl).1

lemma take_app_le {f r : List Step} {t : ℕ} (ht : t ≤ f.length) : (f ++ r).take t = f.take t := by
  rw [List.take_append, show t - f.length = 0 by omega, List.take_zero, List.append_nil]

lemma onSlit_append_z1 {f r : List Step} (hf : Z1 f) : OnSlit (f ++ r) ↔ OnSlit f ∧ OnBarred r := by
  have hfne : f ≠ [] := by rintro rfl; simp [Z1, inc] at hf
  have hfl := List.length_pos_of_ne_nil hfne
  constructor
  · intro h
    refine ⟨fun t ht htf h0 => ?_, fun t htr h0 => ?_⟩
    · have := h t ht (by simp; omega) (by rw [take_app_le htf]; exact h0)
      rwa [take_app_le htf] at this
    · have := h (f.length + t) (by omega) (by simp; omega) (by rw [take_append_add, inc_append, hf.2, h0]; ring)
      rw [take_append_add, inc_append, hf.1] at this; omega
  · rintro ⟨h1, h2⟩ t ht htl h0
    by_cases htf : t ≤ f.length
    · rw [take_app_le htf] at h0 ⊢; exact h1 t ht htf h0
    · obtain ⟨t', rfl⟩ : ∃ t', t = f.length + t' := ⟨t - f.length, by omega⟩
      rw [take_append_add, inc_append, hf.2, zero_add] at h0
      rw [take_append_add, inc_append, hf.1]
      have := h2 t' (by simp at htl; omega) h0; omega

/-- **First visit to `(1,0)`**: `T_m = ∑_a F_{a+1} L_{m-1-a}` for `m ≥ 1`. -/
lemma card_T_split (m : ℕ) (hm : 1 ≤ m) :
    (Tset m).card = ∑ a ∈ range m, (Fset (a + 1)).card * (Loops (m - 1 - a)).card := by
  classical
  set S := (range m).sigma fun a => Fset (a + 1) ×ˢ Loops (m - 1 - a)
  have hS : S.card = ∑ a ∈ range m, (Fset (a + 1)).card * (Loops (m - 1 - a)).card := by
    rw [Finset.card_sigma]; simp only [Finset.card_product]
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, List Step × List Step) => x.2.1 ++ x.2.2) S := by
    rintro ⟨a, ⟨f, r⟩⟩ hx ⟨a', ⟨f', r'⟩⟩ hx' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio, Finset.coe_product,
      Set.mem_prod, Finset.mem_coe, Fset, Loops, Finset.mem_filter, mem_AW, S] at hx hx' e
    have hne : ∀ {g : List Step} {k : ℕ}, g.length = k + 1 → g ≠ [] := by
      intro g k h; rintro rfl; simp at h
    have hff := z1_prefix ⟨hne hx.2.1.1, hx.2.1.2.2.1, by rw [hx.2.1.1]; exact hx.2.1.2.2.2⟩
      ⟨hne hx'.2.1.1, hx'.2.1.2.2.1, by rw [hx'.2.1.1]; exact hx'.2.1.2.2.2⟩ e
    subst hff
    have hrr := List.append_cancel_left e
    subst hrr
    have : a = a' := by omega
    subst this; rfl
  rw [← hS, ← Finset.card_image_of_injOn hinj]
  congr 1
  ext w
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, S, Tset, Fset, Loops,
    Finset.mem_filter, mem_AW]
  constructor
  · rintro ⟨hl, hs, hz⟩
    classical
    have hex : ∃ k, 0 < k ∧ Z1 (w.take k) := ⟨w.length, by omega, by rw [List.take_length]; exact hz⟩
    set k := Nat.find hex
    have hk := Nat.find_spec hex
    have hkle : k ≤ w.length := Nat.find_min' hex ⟨by omega, by rw [List.take_length]; exact hz⟩
    have hmin : ∀ t, 0 < t → t < k → ¬ Z1 (w.take t) := fun t ht htk h => Nat.find_min hex htk ⟨ht, h⟩
    set f := w.take k
    set r := w.drop k
    have hw : w = f ++ r := (List.take_append_drop k w).symm
    have hfl : f.length = k := by simp [f]; omega
    rw [hw, onSlit_append_z1 hk.2] at hs
    have hrz : Z (r) := by
      have := hz; rw [hw] at this; unfold Z1 at this; unfold Z
      rw [inc_append, inc_append, hk.2.1, hk.2.2] at this; omega
    have hrl : r.length = m - 1 - (k - 1) := by simp only [r]; rw [List.length_drop]; omega
    refine ⟨⟨k - 1, ⟨f, r⟩⟩, ⟨(show k - 1 < m by omega), ⟨⟨(show f.length = k - 1 + 1 by omega), hs.1, hk.2,
      fun t ht htl => ?_⟩, ⟨hrl, hs.2, hrz⟩⟩⟩, hw.symm⟩
    · have htl' : t < k := by simp only at htl; omega
      rw [show f.take t = w.take t by simp only [f, List.take_take]; congr 1; omega]
      exact hmin t ht htl'
  · rintro ⟨⟨a, ⟨f, r⟩⟩, hx, rfl⟩
    simp only at hx ⊢
    obtain ⟨ha, ⟨hfl, hfs, hfz, _⟩, ⟨hrl, hrb, hrz⟩⟩ := hx
    refine ⟨by rw [List.length_append]; omega, (onSlit_append_z1 hfz).2 ⟨hfs, hrb⟩, ?_⟩
    unfold Z1; unfold Z1 at hfz; unfold Z at hrz
    rw [inc_append, inc_append, hfz.1, hfz.2, hrz.1, hrz.2]; norm_num

/-! ### The series -/

/-- `T`, walks ending at `(1,0)`. -/
noncomputable def Tser : PowerSeries ℚ := mk fun n => ((Tset n).card : ℚ)

/-- `F`, first visits to `(1,0)`. -/
noncomputable def Fser : PowerSeries ℚ := mk fun n => ((Fset n).card : ℚ)

lemma card_Fset_zero : (Fset 0).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; rw [Fset, Finset.mem_filter, mem_AW, List.length_eq_zero_iff] at hw
  have := hw.2.2.1; rw [hw.1] at this; simp [Z1, inc] at this

lemma card_Tset_zero : (Tset 0).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; rw [Tset, Finset.mem_filter, mem_AW, List.length_eq_zero_iff] at hw
  have := hw.2.2; rw [hw.1] at this; simp [Z1, inc] at this

/-- **`T = F L`.** -/
lemma T_eq_FL : Tser = Fser * Lser := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Fser * coeff j Lser)]
  simp only [Tser, Fser, Lser, coeff_mk]
  rcases n with _ | n
  · simp [card_Tset_zero, card_Fset_zero]
  · rw [card_T_split (n + 1) (by omega)]
    push_cast
    rw [Finset.sum_range_succ' (fun x => ((Fset x).card : ℚ) * ((Loops (n + 1 - x)).card : ℚ)), card_Fset_zero]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha; rw [show n + 1 - (a + 1) = n - a by omega]

/-- **`T = ½(D - D')`** (Corollary 7). -/
lemma T_eq_D : Tser = C (1 / 2 : ℚ) * (Dser - rescale (-1 : ℚ) Dser) := by
  ext n
  rw [Tser, coeff_mk, card_Tset, coeff_C_mul, map_sub, coeff_rescale, Dser, coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : aS 1 0 0 = 0 := by rw [← card_Tset, card_Tset_zero]
    rw [this]; simp
  · rw [cor7 n hn, ← cat_eq_catalan]
    rcases Nat.even_or_odd n with he | ho
    · rw [if_neg (Nat.not_odd_iff_even.2 he), he.neg_one_pow]; ring
    · rw [if_pos ho, ho.neg_one_pow]; ring

/-- **`F = ½(J' - J)`.** -/
lemma F_eq : Fser = C (1 / 2 : ℚ) * (rescale (-1 : ℚ) Jser - Jser) := by
  have hLJJ : Lser * (Jser * rescale (-1 : ℚ) Jser) = 1 := by
    rw [L_eq, show Dser * rescale (-1 : ℚ) Dser * (Jser * rescale (-1 : ℚ) Jser) =
      (Dser * Jser) * rescale (-1 : ℚ) (Dser * Jser) by rw [map_mul]; ring, DJ, map_one, one_mul]
  have hD'J' : rescale (-1 : ℚ) Dser * rescale (-1 : ℚ) Jser = 1 := by rw [← map_mul, DJ, map_one]
  calc Fser = Fser * (Lser * (Jser * rescale (-1 : ℚ) Jser)) := by rw [hLJJ, mul_one]
    _ = Tser * (Jser * rescale (-1 : ℚ) Jser) := by rw [T_eq_FL]; ring
    _ = C (1 / 2 : ℚ) * ((Dser * Jser) * rescale (-1 : ℚ) Jser -
          (rescale (-1 : ℚ) Dser * rescale (-1 : ℚ) Jser) * Jser) := by rw [T_eq_D]; ring
    _ = _ := by rw [DJ, hD'J']; ring

/-- **`F_{2n+1} = C_{2n}`.** -/
lemma F_odd (n : ℕ) : ((Fset (2 * n + 1)).card : ℚ) = cat (2 * n) := by
  have h := congrArg (coeff (2 * n + 1)) F_eq
  rw [Fser, coeff_mk, coeff_C_mul, map_sub, coeff_rescale, Jser, coeff_mk, if_neg (by omega),
    Odd.neg_one_pow ⟨n, rfl⟩] at h
  rw [h, show 2 * n + 1 = 2 * n + 1 from rfl, card_Irr, cat_eq_catalan]; ring

/-! ### Shift, drop the first step, reverse -/

/-- Reversing a step. -/
def negS : Step → Step
  | .inl b => .inl (!b)
  | .inr b => .inr (!b)

/-- The reversed walk. -/
def revW (w : List Step) : List Step := (w.map negS).reverse

lemma inc_hd_negS (w : List Step) : inc hd (w.map negS) = -inc hd w := by
  induction w with
  | nil => simp [inc]
  | cons x w ih => rcases x with b | b <;> cases b <;> simp [inc_cons, ih, negS, hd] <;> ring

lemma inc_hv_negS (w : List Step) : inc hv (w.map negS) = -inc hv w := by
  induction w with
  | nil => simp [inc]
  | cons x w ih => rcases x with b | b <;> cases b <;> simp [inc_cons, ih, negS, hv] <;> ring

lemma inc_reverse {f : Step → ℤ} (w : List Step) : inc f w.reverse = inc f w := by
  simp only [inc, List.map_reverse, List.sum_reverse]

lemma revW_revW (w : List Step) : revW (revW w) = w := by
  simp only [revW, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  congr 1; funext x; rcases x with b | b <;> simp [negS]

lemma length_revW (w : List Step) : (revW w).length = w.length := by simp [revW]

lemma take_revW (w : List Step) (t : ℕ) : (revW w).take t = revW (w.drop (w.length - t)) := by
  rw [revW, List.take_reverse, List.length_map, ← List.map_drop]; rfl

/-- Positions of the reversed walk. -/
lemma inc_take_revW {F : Step → ℤ} (hF : ∀ l : List Step, inc F (l.map negS) = -inc F l) (w : List Step) (t : ℕ) :
    inc F ((revW w).take t) = inc F (w.take (w.length - t)) - inc F w := by
  rw [take_revW, revW, inc_reverse, hF]
  have := List.take_append_drop (w.length - t) w
  have h2 : inc F w = inc F (w.take (w.length - t)) + inc F (w.drop (w.length - t)) := by
    rw [← inc_append, this]
  linarith

lemma inc_revW {F : Step → ℤ} (hF : ∀ l : List Step, inc F (l.map negS) = -inc F l) (w : List Step) :
    inc F (revW w) = -inc F w := by rw [revW, inc_reverse, hF]

lemma inc_take_cons {F : Step → ℤ} (s : Step) (g : List Step) (k : ℕ) :
    inc F ((s :: g).take (k + 1)) = F s + inc F (g.take k) := by rw [List.take_succ_cons, inc_cons]

open Classical in
/-- Walks on the slit plane of length `m` ending at `(-1, 1)` or `(-1, -1)`. -/
noncomputable def Rset (m : ℕ) : Finset (List Step) :=
  (AW Step m).filter fun w => OnSlit w ∧ inc hd w = -1 ∧ (inc hv w = 1 ∨ inc hv w = -1)

lemma card_Rset (m : ℕ) : (Rset m).card = 2 * aS (-1) 1 m := by
  classical
  have e : Rset m = ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = -1 ∧ inc hv w = 1) ∪
      ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = -1 ∧ inc hv w = -1) := by
    ext w; simp only [Rset, Finset.mem_union, Finset.mem_filter]; tauto
  rw [e, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun w _ h1 h2 => by omega)]
  have h1 : ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = -1 ∧ inc hv w = 1).card = aS (-1) 1 m := rfl
  have h2 : ((AW Step m).filter fun w => OnSlit w ∧ inc hd w = -1 ∧ inc hv w = -1).card = aS (-1) (-1) m := rfl
  rw [h1, h2, aS_reflect]; ring

/-- **Shift, drop the first step, reverse**: `F_{2n+1} = a_{-1,1}(2n) + a_{-1,-1}(2n)`. -/
lemma card_F_rev (n : ℕ) (hn : 1 ≤ n) : (Fset (2 * n + 1)).card = (Rset (2 * n)).card := by
  classical
  have hhd : ∀ l : List Step, inc hd (l.map negS) = -inc hd l := inc_hd_negS
  have hhv : ∀ l : List Step, inc hv (l.map negS) = -inc hv l := inc_hv_negS
  refine Finset.card_nbij' (fun f => revW f.tail) (fun w => .inl (decide (inc hv w = 1)) :: revW w) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Fset, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hf
    obtain ⟨hl, hs, hz, hfirst⟩ := hf
    obtain ⟨x, g, rfl⟩ : ∃ x g, f = x :: g := by
      cases f with
      | nil => simp at hl
      | cons x g => exact ⟨x, g, rfl⟩
    simp only [List.length_cons] at hl
    have hgl : g.length = 2 * n := by omega
    have hpos : ∀ F : Step → ℤ, ∀ k, inc F ((x :: g).take (k + 1)) = F x + inc F (g.take k) :=
      fun F k => inc_take_cons x g k
    -- the first step is vertical
    have hx : ∃ b, x = .inl b := by
      rcases x with b | b
      · exact ⟨b, rfl⟩
      · exfalso
        cases b
        · have := hs 1 (by omega) (by simp) (by rw [hpos hv 0]; simp [hv, inc])
          rw [hpos hd 0] at this; simp [hd, inc] at this
        · exact hfirst 1 (by omega) (by omega) ⟨by rw [hpos hd 0]; simp [hd, inc], by rw [hpos hv 0]; simp [hv, inc]⟩
    obtain ⟨b, rfl⟩ := hx
    have hzg : inc hd g = 1 ∧ inc hv g = -pm b := by
      have h1 := hz.1; have h2 := hz.2
      rw [inc_cons] at h1 h2; simp only [hd, hv] at h1 h2; constructor <;> linarith
    simp only [Rset, Finset.coe_filter, Set.mem_setOf_eq, mem_AW, List.tail_cons]
    refine ⟨by rw [length_revW, hgl], fun t ht htl h0 => ?_, by rw [inc_revW hhd, hzg.1],
      by rw [inc_revW hhv, hzg.2]; cases b <;> simp⟩
    rw [length_revW] at htl
    rw [inc_take_revW hhv, hzg.2] at h0
    rw [inc_take_revW hhd, hzg.1]
    -- the point `2n + 1 - t` of the original walk
    set u := g.length - t
    have hu1 := hpos hv u
    have hu2 := hpos hd u
    simp only [hv, hd] at hu1 hu2
    have haxis : inc hv ((Sum.inl b :: g).take (u + 1)) = 0 := by rw [hu1]; linarith
    have hx1 := hs (u + 1) (by omega) (by simp; omega) haxis
    have hne := hfirst (u + 1) (by omega) (by omega)
    have : inc hd ((Sum.inl b :: g).take (u + 1)) ≠ 1 := fun h => hne ⟨h, haxis⟩
    rw [hu2] at hx1 this
    omega
  · intro w hw
    simp only [Rset, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hw
    obtain ⟨hl, hs, h1, h2⟩ := hw
    set b := decide (inc hv w = 1)
    have hb : pm b = inc hv w := by
      rcases h2 with h | h
      · simp [b, h]
      · simp [b, h]
    simp only [Fset, Finset.coe_filter, Set.mem_setOf_eq, mem_AW]
    have hpos : ∀ F : Step → ℤ, (∀ l : List Step, inc F (l.map negS) = -inc F l) → ∀ k ≤ w.length,
        inc F ((Sum.inl b :: revW w).take (k + 1)) = F (.inl b) + inc F (w.take (w.length - k)) - inc F w := by
      intro F hF k hk; rw [inc_take_cons, inc_take_revW hF]; ring
    have hZ : Z1 (Sum.inl b :: revW w) := by
      constructor
      · rw [inc_cons, inc_revW hhd, h1]; simp [hd]
      · rw [inc_cons, inc_revW hhv, ← hb]; simp [hv]
    refine ⟨by simp [length_revW, hl], fun t ht htl h0 => ?_, hZ, fun t ht htl hz1 => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [List.length_cons, length_revW] at htl
      rw [hpos hv hhv k (by omega)] at h0
      rw [hpos hd hhd k (by omega), h1]
      simp only [hv, hd] at h0 ⊢
      rw [← hb] at h0
      rcases Nat.eq_zero_or_pos (w.length - k) with hj | hj
      · rw [hj] at h0 ⊢; simp [inc] at h0 ⊢
      · have := hs (w.length - k) hj (by omega) (by linarith)
        linarith
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      have e1 := hz1.1; have e2 := hz1.2
      rw [hpos hd hhd k (by omega), h1] at e1
      rw [hpos hv hhv k (by omega), ← hb] at e2
      simp only [hv, hd] at e1 e2
      have hj : 0 < w.length - k := by omega
      have := hs (w.length - k) hj (by omega) (by linarith)
      linarith
  · intro f hf
    simp only [Fset, Finset.coe_filter, Set.mem_setOf_eq, mem_AW] at hf
    obtain ⟨hl, hs, hz, hfirst⟩ := hf
    obtain ⟨x, g, rfl⟩ : ∃ x g, f = x :: g := by
      cases f with
      | nil => simp at hl
      | cons x g => exact ⟨x, g, rfl⟩
    simp only [List.tail_cons, revW_revW, List.cons.injEq, and_true]
    have hzv : inc hv g = -hv x := by have := hz.2; rw [inc_cons] at this; linarith
    rcases x with b | b
    · simp only [inc_revW hhv, hzv]; cases b <;> simp [hv]
    · exfalso
      cases b
      · have := hs 1 (by omega) (by simp) (by rw [List.take_succ_cons, inc_cons]; simp [hv, inc])
        rw [List.take_succ_cons, inc_cons] at this; simp [hd, inc] at this
      · exact hfirst 1 (by omega) (by simp at hl; omega)
          ⟨by rw [List.take_succ_cons, inc_cons]; simp [hd, inc], by rw [List.take_succ_cons, inc_cons]; simp [hv, inc]⟩
  · intro w _; simp [revW_revW]

/-- **236(c)**: `a_{-1,1}(2n) = ½ C_{2n}` for `n ≥ 1`. -/
theorem am11 (n : ℕ) (hn : 1 ≤ n) : (aS (-1) 1 (2 * n) : ℚ) = cat (2 * n) / 2 := by
  have h := F_odd n
  rw [card_F_rev n hn, card_Rset] at h
  push_cast at h; linarith

end Slit236
