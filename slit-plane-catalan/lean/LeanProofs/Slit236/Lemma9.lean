import LeanProofs.Slit236.Prop8

/-!
# Stanley's Problems 236–237: Lemma 9, primitive barred loops

A barred loop is *primitive* if it is nonempty and returns to the origin only at its end; `P m` counts them.
**`lemma9`**: `P_{2r} = 2 C_{2r-1} + L_{2r-2}` for `r ≥ 1`, and `P_m = 0` for odd `m` (`P_odd`).

The note's proof, with signed graded sets written as series (`X·Y` is the product):
* `𝒟·𝒥` cancels to the empty pair (detach or attach an irreducible piece), so `D J = 1` with `J = 1 - X D`: an
  irreducible Dyck path is a Dyck path with a first and last step added (`card_Irr`), and Dyck paths split off their
  first irreducible piece (`card_DP_succ`, the Catalan recursion).
* `ℒ·𝒬` cancels in the same way (detach or attach a primitive loop, `card_loop_succ`), so `L Q = 1`.
* With `L = D D'` (Proposition 8): `L J J' = (D J)(D' J') = 1`, hence `Q = J J'` (`Q_eq`).
* Coefficient `2r` of `J J' = 1 - X (D - D') - X^2 D D'` is `-2 C_{2r-1} - L_{2r-2}`.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset PowerSeries

/-! ### Irreducible Dyck paths -/

open Classical in
/-- Irreducible Dyck paths of semilength `b`. -/
noncomputable def Irr (b : ℕ) : Finset (List Bool) := (AW Bool (2 * b)).filter (Prim pm)

lemma prim_wrap {A : List Bool} (hA : Bal pm A) : Prim pm (true :: (A ++ [false])) := by
  refine ⟨by simp, by rw [inc_cons, inc_append, hA.2]; simp [inc], fun k hk hkl => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.take_succ_cons, inc_cons, pm_true]
  simp only [List.length_cons, List.length_append, List.length_nil] at hkl
  rw [inc_take_le (by omega)]
  have := hA.1 k'; linarith

/-- **Irreducible Dyck paths of semilength `b + 1` number `C_b`** (strip the first and last step). -/
lemma card_Irr (b : ℕ) : (Irr (b + 1)).card = catalan b := by
  classical
  rw [← card_DP]
  symm
  refine Finset.card_bij (fun A _ => true :: (A ++ [false])) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hl, hb⟩ := mem_DP.1 hA
    rw [Irr, Finset.mem_filter, mem_AW]
    exact ⟨by simp [hl]; ring, prim_wrap hb⟩
  · intro A _ A' _ h
    simp only [List.cons.injEq, true_and] at h
    exact List.append_cancel_right h
  · intro p hp
    rw [Irr, Finset.mem_filter, mem_AW] at hp
    obtain ⟨hl, hpr⟩ := hp
    cases p with
    | nil => exact absurd rfl hpr.1
    | cons c y =>
      have hc : c = true := by
        cases c
        · have := hpr.2.2 1 (by omega) (by simp only [List.length_cons] at hl ⊢; omega); simp [inc] at this
        · rfl
      subst hc
      have hy : inc pm y = -1 := by have := hpr.2.1; rw [inc_cons] at this; simp at this; linarith
      obtain ⟨A, B, hA, rfl⟩ := fp_exists ⟨y.length, by rw [List.take_length, hy]; norm_num⟩
      have hB : B = [] := by
        by_contra hne
        have hlen : A.length + 2 < (true :: (A ++ false :: B)).length := by
          simp only [List.length_cons, List.length_append]
          have := List.length_pos_of_ne_nil hne; omega
        have := hpr.2.2 (A.length + 2) (by omega) hlen
        rw [show A.length + 2 = (A.length + 1) + 1 by omega, List.take_succ_cons, inc_cons] at this
        have h' := inc_take_split (B := B) hA.2 0
        rw [add_zero, List.take_zero, inc_nil, add_zero] at h'
        rw [h', pm_true] at this; norm_num at this
      subst hB
      refine ⟨A, mem_DP.2 ⟨?_, hA⟩, rfl⟩
      simp only [List.length_cons, List.length_append, List.length_nil] at hl; omega

/-! ### Primitive loops -/

/-- Back at the origin. -/
def Z (w : List Step) : Prop := inc hd w = 0 ∧ inc hv w = 0

/-- A primitive loop (without the barred condition). -/
def PrimZ (p : List Step) : Prop := p ≠ [] ∧ Z p ∧ ∀ t, 0 < t → t < p.length → ¬ Z (p.take t)

lemma z_append {p r : List Step} (hp : Z p) : Z (p ++ r) ↔ Z r := by
  unfold Z; rw [inc_append, inc_append, hp.1, hp.2, zero_add, zero_add]

lemma primZ_prefix {p p' r r' : List Step} (hp : PrimZ p) (hp' : PrimZ p') (e : p ++ r = p' ++ r') : p = p' := by
  have key : ∀ {a b c d : List Step}, PrimZ a → PrimZ b → a ++ c = b ++ d → ¬ a.length < b.length := by
    intro a b c d ha hb e hlt
    have h1 : (a ++ c).take a.length = a := by simp
    have h2 : (b ++ d).take a.length = b.take a.length := List.take_append_of_le_length hlt.le
    rw [e, h2] at h1
    exact hb.2.2 a.length (List.length_pos_of_ne_nil ha.1) hlt (by rw [h1]; exact ha.2.1)
  have hl : p.length = p'.length := by
    have := key hp hp' e; have := key hp' hp e.symm; omega
  exact (List.append_inj e hl).1

lemma exists_first_return {w : List Step} (hw : Z w) (hne : w ≠ []) :
    ∃ p r, PrimZ p ∧ Z r ∧ w = p ++ r := by
  classical
  have hex : ∃ k, 0 < k ∧ Z (w.take k) := ⟨w.length, List.length_pos_of_ne_nil hne, by rw [List.take_length]; exact hw⟩
  set k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkle : k ≤ w.length := Nat.find_min' hex ⟨List.length_pos_of_ne_nil hne, by rw [List.take_length]; exact hw⟩
  refine ⟨w.take k, w.drop k, ⟨?_, hk.2, fun j hj hjk => ?_⟩, ?_, (List.take_append_drop k w).symm⟩
  · intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> [omega; exact hne h]
  · rw [List.length_take] at hjk
    rw [List.take_take, min_eq_left (by omega)]
    exact fun h => Nat.find_min hex (show j < k by omega) ⟨hj, h⟩
  · have := hw; rw [← List.take_append_drop k w] at this; exact (z_append hk.2).1 this

lemma onBarred_append {p r : List Step} (hp : Z p) : OnBarred (p ++ r) ↔ OnBarred p ∧ OnBarred r := by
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
noncomputable def Loops (m : ℕ) : Finset (List Step) := (AW Step m).filter fun w => OnBarred w ∧ Z w

open Classical in
/-- Primitive barred loops of length `m`. -/
noncomputable def PLoops (m : ℕ) : Finset (List Step) := (AW Step m).filter fun w => OnBarred w ∧ PrimZ w

/-- `P_m`. -/
noncomputable def P (m : ℕ) : ℕ := (PLoops m).card

lemma card_Loops (m : ℕ) : (Loops m).card = aB 0 0 m := by
  classical
  rw [Loops, aB]
  exact congrArg Finset.card (Finset.filter_congr fun w _ => by unfold Z; tauto)

/-- **Detaching the first primitive loop**: `L_m = ∑_b P_{b+1} L_{m-1-b}` for `m ≥ 1`. -/
lemma card_loop_succ (m : ℕ) (hm : 1 ≤ m) :
    (Loops m).card = ∑ b ∈ range m, (PLoops (b + 1)).card * (Loops (m - 1 - b)).card := by
  classical
  set S := (range m).sigma fun b => PLoops (b + 1) ×ˢ Loops (m - 1 - b)
  have hS : S.card = ∑ b ∈ range m, (PLoops (b + 1)).card * (Loops (m - 1 - b)).card := by
    rw [Finset.card_sigma]; simp only [Finset.card_product]
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, List Step × List Step) => x.2.1 ++ x.2.2) S := by
    rintro ⟨b, ⟨p, r⟩⟩ hx ⟨b', ⟨p', r'⟩⟩ hx' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio, Finset.coe_product,
      Set.mem_prod, Finset.mem_coe, PLoops, Loops, Finset.mem_filter, mem_AW, S] at hx hx' e
    have hpp := primZ_prefix hx.2.1.2.2 hx'.2.1.2.2 e
    subst hpp
    have hrr := List.append_cancel_left e
    subst hrr
    have : b = b' := by omega
    subst this; rfl
  rw [← hS, ← Finset.card_image_of_injOn hinj]
  congr 1
  ext w
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, S, Loops, PLoops,
    Finset.mem_filter, mem_AW]
  constructor
  · rintro ⟨hl, hb, hz⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := exists_first_return hz (by rintro rfl; simp at hl; omega)
    rw [onBarred_append hp.2.1] at hb
    have hpl := List.length_pos_of_ne_nil hp.1
    simp only [List.length_append] at hl
    exact ⟨⟨p.length - 1, ⟨p, r⟩⟩, ⟨(show p.length - 1 < m by omega), ⟨⟨(show p.length = p.length - 1 + 1 by omega),
      hb.1, hp⟩, ⟨(show r.length = m - 1 - (p.length - 1) by omega), hb.2, hr⟩⟩⟩, rfl⟩
  · rintro ⟨⟨b, ⟨p, r⟩⟩, ⟨hb, ⟨hpl, hpb, hp⟩, ⟨hrl, hrb, hr⟩⟩, rfl⟩
    simp only at hb hpl hrl hpb hp hrb hr ⊢
    exact ⟨by rw [List.length_append]; omega, (onBarred_append hp.2.1).2 ⟨hpb, hrb⟩, (z_append hp.2.1).2 hr⟩

lemma length_lefts_add_rights : ∀ w : List Step, (lefts w).length + (rights w).length = w.length
  | [] => rfl
  | .inl b :: w => by have := length_lefts_add_rights w; simp only [lefts_inl, rights_inl, List.length_cons]; omega
  | .inr b :: w => by have := length_lefts_add_rights w; simp only [lefts_inr, rights_inr, List.length_cons]; omega

lemma loop_even {w : List Step} (hz : Z w) : Even w.length := by
  have h1 := length_lefts_add_rights w
  have hv := hz.2; have hh := hz.1
  rw [inc_hv, inc_pm_eq] at hv; rw [inc_hd, inc_pm_eq] at hh
  exact ⟨(lefts w).count true + (rights w).count true, by omega⟩

/-- **`P_m = 0` for odd `m`.** -/
lemma P_odd {m : ℕ} (hm : Odd m) : P m = 0 := by
  classical
  rw [P, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [PLoops, Finset.mem_filter, mem_AW] at hw
  have := loop_even hw.2.2.2.1
  rw [hw.1] at this
  exact (Nat.not_even_iff_odd.2 hm) this

/-! ### The series -/

/-- Dyck paths by semilength. -/
noncomputable def Dser : PowerSeries ℚ := mk fun n => (catalan n : ℚ)

/-- The empty object (`+`) and the irreducible Dyck paths (`-`). -/
noncomputable def Jser : PowerSeries ℚ := mk fun n => if n = 0 then 1 else -((Irr n).card : ℚ)

/-- Barred loops. -/
noncomputable def Lser : PowerSeries ℚ := mk fun n => ((Loops n).card : ℚ)

/-- The empty object (`+`) and the primitive loops (`-`). -/
noncomputable def Qser : PowerSeries ℚ := mk fun n => if n = 0 then 1 else -((PLoops n).card : ℚ)

lemma Jser_eq : Jser = 1 - X * Dser := by
  ext n
  rw [Jser, coeff_mk, map_sub, coeff_one]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, Dser, coeff_mk, card_Irr]; simp

/-- **`𝒟·𝒥` cancels**: `D J = 1`, the Catalan recursion (first irreducible piece). -/
lemma DJ : Dser * Jser = 1 := by
  rw [Jser_eq]
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_one]
  rcases n with _ | n
  · simp [Dser]
  · rw [show Dser * (X * Dser) = X * (Dser * Dser) by ring, coeff_succ_X_mul, coeff_mul, Dser, coeff_mk]
    simp only [coeff_mk]
    rw [catalan_succ']; push_cast; simp

/-- **`ℒ·𝒬` cancels**: `L Q = 1` (first primitive loop). -/
lemma LQ : Lser * Qser = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Lser * coeff j Qser), coeff_one]
  simp only [Lser, Qser, coeff_mk]
  rcases n with _ | n
  · simp only [Finset.sum_range_one, if_true]
    have : (Loops 0).card = 1 := by
      classical
      rw [Loops, Finset.card_eq_one]; refine ⟨[], ?_⟩
      ext w; simp only [Finset.mem_filter, mem_AW, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun t _ _ => by simp [inc], by simp [Z, inc]⟩
    rw [this]; simp
  · rw [if_neg (Nat.succ_ne_zero n), Finset.sum_range_succ, Nat.sub_self, if_pos rfl, mul_one]
    have hL : ((Loops (n + 1)).card : ℚ) =
        ∑ b ∈ range (n + 1), ((PLoops (b + 1)).card : ℚ) * (Loops (n + 1 - 1 - b)).card := by
      rw [card_loop_succ (n + 1) (by omega)]; push_cast; rfl
    have e : ∑ b ∈ range (n + 1), ((PLoops (b + 1)).card : ℚ) * (Loops (n + 1 - 1 - b)).card =
        ∑ i ∈ range (n + 1), ((PLoops (n + 1 - i)).card : ℚ) * (Loops i).card := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i + 1 = n + 1 - i by omega, show n + 1 - 1 - (n + 1 - 1 - i) = i by omega]
    have e2 : ∑ i ∈ range (n + 1), ((Loops i).card : ℚ) *
        (if n + 1 - i = 0 then 1 else -((PLoops (n + 1 - i)).card : ℚ)) =
        -∑ i ∈ range (n + 1), ((PLoops (n + 1 - i)).card : ℚ) * (Loops i).card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]; ring
    rw [e2, hL, e]; ring

/-- `L = D D'` (Proposition 8). -/
lemma L_eq : Lser = Dser * rescale (-1 : ℚ) Dser := by
  ext n
  rw [Lser, coeff_mk, card_Loops, prop8, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Dser * coeff j (rescale (-1 : ℚ) Dser)),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [Dser, coeff_rescale, coeff_mk, cat_eq_catalan]
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]; ring

/-- **`Q = J J'`.** -/
lemma Q_eq : Qser = Jser * rescale (-1 : ℚ) Jser := by
  have h1 : Lser * (Jser * rescale (-1 : ℚ) Jser) = 1 := by
    rw [L_eq, show Dser * rescale (-1 : ℚ) Dser * (Jser * rescale (-1 : ℚ) Jser) =
      (Dser * Jser) * rescale (-1 : ℚ) (Dser * Jser) by rw [map_mul]; ring, DJ, map_one, one_mul]
  calc Qser = Qser * (Lser * (Jser * rescale (-1 : ℚ) Jser)) := by rw [h1, mul_one]
    _ = (Lser * Qser) * (Jser * rescale (-1 : ℚ) Jser) := by ring
    _ = _ := by rw [LQ, one_mul]

/-- **Lemma 9**: `P_{2r} = 2 C_{2r-1} + L_{2r-2}` for `r ≥ 1`. -/
theorem lemma9 (r : ℕ) (hr : 1 ≤ r) : (P (2 * r) : ℚ) = 2 * catalan (2 * r - 1) + aB 0 0 (2 * r - 2) := by
  have hJ' : rescale (-1 : ℚ) Jser = 1 + X * rescale (-1 : ℚ) Dser := by
    rw [Jser_eq, map_sub, map_one, map_mul, rescale_X, map_neg, map_one]; ring
  have e : Jser * rescale (-1 : ℚ) Jser =
      1 - X * (Dser - rescale (-1 : ℚ) Dser) - X ^ 2 * Lser := by
    rw [hJ', Jser_eq, L_eq]; ring
  have hc := congrArg (coeff (2 * r)) Q_eq
  rw [e] at hc
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [show 2 * (s + 1) = (2 * s + 1) + 1 by ring] at hc
  rw [map_sub, map_sub, coeff_one, coeff_succ_X_mul, pow_two, mul_assoc, coeff_succ_X_mul,
    show 2 * s + 1 = 2 * s + 1 from rfl] at hc
  rw [show 2 * s + 1 = (2 * s) + 1 by rfl, coeff_succ_X_mul] at hc
  simp only [Qser, coeff_mk, map_sub, Dser, coeff_rescale, Lser] at hc
  rw [if_neg (by omega), if_neg (by omega)] at hc
  rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, show 2 * s + 1 + 1 - 1 = 2 * s + 1 by omega,
    show 2 * s + 1 + 1 - 2 = 2 * s by omega, ← card_Loops, P]
  rw [Odd.neg_one_pow ⟨s, rfl⟩] at hc
  linarith

end Slit236
