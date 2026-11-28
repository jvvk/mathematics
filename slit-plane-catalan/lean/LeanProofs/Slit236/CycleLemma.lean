import LeanProofs.Slit236.Passage

/-!
# Stanley's Problems 236–237: the cycle lemma for forest codes (Lemma 5)

A word `x` of `n = 2e + k` steps `±1` with `e` up-steps has increment `-k`. Write `P t` for its height after `t`
steps. The rotation starting at `r` is a forest code exactly when `P r` is a strict record low (below every earlier
height) and no later height drops to `P r - k` (`rotate_mem_KC_iff`). Record lows are first visits, one per level, so
the good starts are the first visits to the `k` lowest levels `M, …, M + k - 1`, where `M` is the minimum height
(`card_good`): **exactly `k` of the `n` rotations are forest codes**. Counting pairs (word, start), periodic words
included, gives **`cycle_lemma`**: `n |KC n k| = k C(n, e)`, the forest count `F(k, e)` of Lemma 5.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

/-- The increment of a word of `±1` steps. -/
lemma inc_pm_eq (x : List Bool) : inc pm x = 2 * (x.count true : ℤ) - x.length := by
  induction x with
  | nil => simp [inc]
  | cons b x ih => rw [inc_cons, ih]; cases b <;> simp <;> ring

/-- Heights of a rotation, for any total increment. -/
lemma inc_take_rotate_gen {x : List Bool} {r t : ℕ} (hr : r < x.length) (ht : t ≤ x.length) :
    inc pm ((x.rotate r).take t) = if r + t ≤ x.length then inc pm (x.take (r + t)) - inc pm (x.take r)
      else inc pm (x.take (r + t - x.length)) + inc pm x - inc pm (x.take r) := by
  set n := x.length
  rw [List.rotate_eq_drop_append_take hr.le, List.take_append, List.length_drop]
  have hsplit : inc pm x = inc pm (x.take r) + inc pm (x.drop r) := by
    rw [← inc_append, List.take_append_drop]
  split_ifs with h
  · rw [show t - (n - r) = 0 by omega, List.take_zero, List.append_nil, List.take_add, inc_append]; ring
  · rw [List.take_of_length_le (by rw [List.length_drop]; omega), List.take_take, min_eq_left (by omega),
      inc_append, show t - (n - r) = r + t - n by omega]
    linarith

lemma inc_take_succ {x : List Bool} {t : ℕ} (ht : t < x.length) :
    inc pm (x.take (t + 1)) = inc pm (x.take t) + pm x[t] := by
  rw [List.take_succ, List.getElem?_eq_getElem ht, Option.toList_some, inc_append, inc_cons, inc_nil, add_zero]

lemma pm_eq (b : Bool) : pm b = 1 ∨ pm b = -1 := by cases b <;> simp

section Good

variable {x : List Bool} {k : ℕ} (hk : 1 ≤ k) (hx : inc pm x = -(k : ℤ))

local notation "P" => fun t => inc pm (List.take t x)

/-- Good starts: strict record lows not followed by a drop of `k`. -/
def Good (x : List Bool) (k : ℕ) (r : ℕ) : Prop :=
  (∀ s < r, inc pm (x.take r) < inc pm (x.take s)) ∧
    ∀ s, r < s → s < x.length → inc pm (x.take r) - k < inc pm (x.take s)

include hk hx in
lemma rotate_mem_KC_iff {r : ℕ} (hr : r < x.length) : x.rotate r ∈ KC x.length k ↔ Good x k r := by
  set n := x.length
  rw [mem_KC, List.length_rotate, inc_rotate, hx]
  refine (and_iff_right rfl).trans ((and_iff_right rfl).trans ?_)
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s hs1 hs2 => ?_⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs0
      · have := h (n - r) (by omega)
        rw [inc_take_rotate_gen hr (by omega), if_pos (by omega), show r + (n - r) = n by omega,
          List.take_length, hx] at this
        simp only [List.take_zero, inc_nil]; linarith
      · have := h (n - r + s) (by omega)
        rw [inc_take_rotate_gen hr (by omega), if_neg (by omega), show r + (n - r + s) - n = s by omega, hx] at this
        linarith
    · have := h (s - r) (by omega)
      rw [inc_take_rotate_gen hr (by omega), if_pos (by omega), show r + (s - r) = s by omega] at this
      linarith
  · rintro ⟨h1, h2⟩ t ht
    rw [inc_take_rotate_gen hr ht.le]
    split_ifs with h
    · rcases Nat.lt_or_ge (r + t) n with h' | h'
      · rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simp only [add_zero, sub_self]; push_cast; omega
        · have := h2 (r + t) (by omega) h'; linarith
      · have e : r + t = n := by omega
        have hr0 : 0 < r := by omega
        have := h1 0 hr0
        rw [e, List.take_length, hx]
        simp only [List.take_zero, inc_nil] at this; linarith
    · have := h1 (r + t - n) (by omega)
      rw [hx]; linarith

include hk hx in
/-- **Exactly `k` rotations are forest codes.** -/
lemma card_good : ((range x.length).filter fun r => x.rotate r ∈ KC x.length k).card = k := by
  classical
  set n := x.length
  have hn : 0 < n := by
    by_contra h
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    rw [this] at hx; simp [inc] at hx; omega
  have hne : ((range n).image P).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)⟩
  set M := ((range n).image P).min' hne with hM
  have hMle : ∀ s < n, M ≤ inc pm (x.take s) := fun s hs =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hs))
  obtain ⟨s0, hs0, hPs0⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  rw [Finset.mem_range] at hs0
  rw [← hM] at hPs0
  have hMtop : M + k - 1 ≤ 0 := by
    have hst := inc_take_succ (show n - 1 < x.length by omega)
    rw [show n - 1 + 1 = n by omega, List.take_length, hx] at hst
    have := hMle (n - 1) (by omega)
    rcases pm_eq x[n - 1] with h | h <;> rw [h] at hst <;> linarith
  refine Eq.trans (b := (Finset.Icc M (M + k - 1)).card) ?_ (by rw [Int.card_Icc]; omega)
  refine Finset.card_bij (fun r _ => inc pm (x.take r)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    have hg := (rotate_mem_KC_iff hk hx hr.1).1 hr.2
    rw [Finset.mem_Icc]
    refine ⟨hMle r hr.1, ?_⟩
    rcases lt_trichotomy s0 r with h | rfl | h
    · have := hg.1 s0 h; rw [hPs0] at this; linarith [hMle r hr.1]
    · rw [← hPs0]; omega
    · have := hg.2 s0 h hs0; rw [hPs0] at this; omega
  · intro r hr r' hr' e
    rw [Finset.mem_filter, Finset.mem_range] at hr hr'
    have hg := (rotate_mem_KC_iff hk hx hr.1).1 hr.2
    have hg' := (rotate_mem_KC_iff hk hx hr'.1).1 hr'.2
    rcases lt_trichotomy r r' with h | h | h
    · have := hg'.1 r h; linarith
    · exact h
    · have := hg.1 r' h; linarith
  · intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hex : ∃ s, s < n ∧ inc pm (x.take s) ≤ ℓ := ⟨s0, hs0, by rw [hPs0]; exact hℓ.1⟩
    set r := Nat.find hex with hr
    obtain ⟨hrn, hrl⟩ : r < n ∧ inc pm (x.take r) ≤ ℓ := Nat.find_spec hex
    have hmin : ∀ s < r, ℓ < inc pm (x.take s) := fun s hs => by
      have := Nat.find_min hex hs
      rw [not_and, not_le] at this
      exact this (by omega)
    have hval : inc pm (x.take r) = ℓ := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0] at hrl ⊢; simp only [List.take_zero, inc_nil] at hrl ⊢; omega
      · have hprev := hmin (r - 1) (by omega)
        have hst := inc_take_succ (show r - 1 < x.length by omega)
        rw [show r - 1 + 1 = r by omega] at hst
        rcases pm_eq x[r - 1] with h | h <;> rw [h] at hst <;> omega
    refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hrn, (rotate_mem_KC_iff hk hx hrn).2
      ⟨fun s hs => by rw [hval]; exact hmin s hs, fun s _ hs2 => by rw [hval]; have := hMle s hs2; omega⟩⟩, hval⟩

end Good

/-- **The cycle lemma**: `n |KC n k| = k C(n, e)` for `n = 2e + k`, `k ≥ 1`. -/
theorem cycle_lemma (e k : ℕ) (hk : 1 ≤ k) :
    (2 * e + k) * (KC (2 * e + k) k).card = k * (2 * e + k).choose e := by
  classical
  set n := 2 * e + k
  set X := (AW Bool n).filter fun x => x.count true = e
  have hX : ∀ x ∈ X, inc pm x = -(k : ℤ) := by
    intro x hx
    rw [Finset.mem_filter, mem_AW] at hx
    rw [inc_pm_eq, hx.1, hx.2]; simp only [n]; push_cast; ring
  -- count pairs (word, good start) in two ways
  have h1 : ∑ x ∈ X, ((range n).filter fun r => x.rotate r ∈ KC n k).card = k * X.card := by
    rw [Finset.card_eq_sum_ones X, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hl : x.length = n := mem_AW.1 (Finset.mem_filter.1 hx).1
    have := card_good hk (hX x hx)
    rw [hl] at this; rw [this]
  have h2 : ∑ x ∈ X, ((range n).filter fun r => x.rotate r ∈ KC n k).card = n * (KC n k).card := by
    rw [← Finset.card_sigma, mul_comm, ← Finset.card_range n, ← Finset.card_product, Finset.card_range]
    refine Finset.card_nbij' (fun p => (p.1.rotate p.2, p.2)) (fun q => ⟨q.1.rotate (n - q.2), q.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨x, r⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact ⟨hp.2.2, hp.2.1⟩
    · rintro ⟨y, r⟩ hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      obtain ⟨hy, hr⟩ := hq
      have hyl : y.length = n := (mem_KC.1 hy).1
      have hyc : y.count true = e := by
        have h := (mem_KC.1 hy).2.1
        rw [inc_pm_eq, hyl] at h; push_cast at h; omega
      refine ⟨Finset.mem_filter.2 ⟨mem_AW.2 (by rw [List.length_rotate, hyl]),
        by rw [(List.rotate_perm y _).count_eq, hyc]⟩, hr, ?_⟩
      rw [List.rotate_rotate, show n - r + r = y.length by omega, List.rotate_length]; exact hy
    · rintro ⟨x, r⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp
      have hxl : x.length = n := mem_AW.1 (Finset.mem_filter.1 hp.1).1
      simp only [List.rotate_rotate, show r + (n - r) = x.length by omega, List.rotate_length]
    · rintro ⟨y, r⟩ hq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq
      have hyl : y.length = n := (mem_KC.1 hq.1).1
      simp only [List.rotate_rotate, show n - r + r = y.length by omega, List.rotate_length]
  have hXc : X.card = n.choose e := card_count_true n e
  rw [← hXc, ← h1, h2]

end Slit236
