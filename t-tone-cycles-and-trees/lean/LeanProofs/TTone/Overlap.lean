import LeanProofs.TTone.Pattern

/-!
# The pattern for `t = C(m, 2) + r` and its overlaps

Slots are the pairs `(x, y)` with `2 ≤ x, y ≤ m` and `x + y ≥ m + 2` (arrive by `x`, leave by `y`,
next slot `(y, x)`) and `r` slots with gap `m + 1` on both sides. The point is that two vertices at
distance `d ≥ m + 2` share at most `d - 2` colours.
-/

open Finset

namespace TTone

/-- The pairs of consecutive gaps. -/
def pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 2 m ×ˢ Icc 2 m).filter fun p ↦ m + 2 ≤ p.1 + p.2

lemma mem_pairs {m : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs m ↔ (2 ≤ p.1 ∧ p.1 ≤ m) ∧ (2 ≤ p.2 ∧ p.2 ≤ m) ∧ m + 2 ≤ p.1 + p.2 := by
  simp [pairs, and_assoc]

/-- The slots: pairs of gaps, and `r` slots of gap `m + 1`. -/
abbrev Slot (m r : ℕ) := {p // p ∈ pairs m} ⊕ Fin r

/-- The pattern for `t = C(m, 2) + r`. -/
def pat (m r : ℕ) : Pattern (Slot m r) where
  dual := Sum.map (fun p ↦ ⟨p.1.swap, by
    have := mem_pairs.1 p.2; rw [mem_pairs]; simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩) id
  dual_dual := by rintro (p | i) <;> simp
  arr := Sum.elim (fun p ↦ p.1.1) fun _ ↦ m + 1
  arr_pos := by
    rintro (p | i)
    · have := mem_pairs.1 p.2; simp only [Sum.elim_inl]; omega
    · simp

/-! ### Counting pairs `(x, y)` by the number of hops -/

/-- A set of pairs, determined by a coordinate `g` lying in `[lo, hi]` in one class mod `k`. -/
lemma card_ap {A : Finset (ℕ × ℕ)} {k lo hi : ℕ} (g : ℕ × ℕ → ℕ)
    (hb : ∀ p ∈ A, lo ≤ g p ∧ g p ≤ hi) (hi' : ∀ p ∈ A, ∀ p' ∈ A, g p = g p' → p = p')
    (hc : ∀ p ∈ A, ∀ p' ∈ A, g p ≡ g p' [MOD k]) : A.card = 0 ∨ (A.card - 1) * k + lo ≤ hi := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  right
  have hle : A.card ≤ ((hi - lo) / k + 1) := by
    rw [← card_range ((hi - lo) / k + 1)]
    refine card_le_card_of_injOn (fun p ↦ (g p - lo) / k) (fun p hp ↦ ?_) fun p hp p' hp' h ↦ ?_
    · have := hb p hp
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · refine hi' p hp p' hp' ?_
      have h1 := hb p hp
      have h2 := hb p' hp'
      have h3 : g p - lo ≡ g p' - lo [MOD k] := by
        refine Nat.ModEq.add_right_cancel' lo ?_
        rw [Nat.sub_add_cancel h1.1, Nat.sub_add_cancel h2.1]; exact hc p hp p' hp'
      have h4 := Nat.div_add_mod (g p - lo) k
      have h5 := Nat.div_add_mod (g p' - lo) k
      simp only at h
      rw [h, h3] at h4
      omega
  have h1 : (A.card - 1) * k ≤ (hi - lo) / k * k := Nat.mul_le_mul_right _ (Nat.sub_le_of_le_add hle)
  have h2 := Nat.div_mul_le_self (hi - lo) k
  have h3 := hb p₀ hp₀
  omega

/-- `2 q` hops: `d = q (x + y)`. -/
def E (m d q : ℕ) : Finset (ℕ × ℕ) := (pairs m).filter fun p ↦ d = q * (p.1 + p.2)

/-- `2 q + 1` hops: `d = q (x + y) + y`. -/
def O (m d q : ℕ) : Finset (ℕ × ℕ) := (pairs m).filter fun p ↦ d = q * (p.1 + p.2) + p.2

lemma E_bound {m d q : ℕ} (hq : 0 < q) : (E m d q).card = 0 ∨
    (((E m d q).card - 1) + 2 ≤ m ∧ q * ((E m d q).card - 1) + d ≤ 2 * q * m) := by
  rcases (E m d q).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · simp [h]
  have hinj : ∀ p ∈ E m d q, ∀ p' ∈ E m d q, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hp').2
    have := Nat.eq_of_mul_eq_mul_left hq (h1.symm.trans h2)
    exact Prod.ext h (by omega)
  have h1 := card_ap (A := E m d q) (lo := 2) (hi := m) (k := 1) Prod.fst
    (fun p hp ↦ (mem_pairs.1 (mem_filter.1 hp).1).1) hinj fun _ _ _ _ ↦ Nat.modEq_one
  have hs := (mem_filter.1 hp₀).2
  have h2 := card_ap (A := E m d q) (lo := p₀.1 + p₀.2 - m) (hi := m) (k := 1) Prod.fst
    (fun p hp ↦ by
      have h3 := mem_pairs.1 (mem_filter.1 hp).1
      have := Nat.eq_of_mul_eq_mul_left hq ((mem_filter.1 hp).2.symm.trans hs)
      omega) hinj fun _ _ _ _ ↦ Nat.modEq_one
  rcases h1 with h1 | h1
  · exact Or.inl h1
  rcases h2 with h2 | h2
  · exact Or.inl h2
  refine Or.inr ⟨by omega, ?_⟩
  have h3 : (E m d q).card - 1 + (p₀.1 + p₀.2) ≤ 2 * m := by omega
  calc q * ((E m d q).card - 1) + d = q * ((E m d q).card - 1 + (p₀.1 + p₀.2)) := by
        rw [mul_add, ← hs]
    _ ≤ q * (2 * m) := Nat.mul_le_mul_left _ h3
    _ = 2 * q * m := by ring

lemma O_bound {m d q : ℕ} (hq : 0 < q) : (O m d q).card = 0 ∨
    (((O m d q).card - 1) * (q + 1) + 2 ≤ m ∧ d ≤ (2 * q + 1) * m ∧
      ((O m d q).card - 1) * (q + 1) + (q + 1) * (m + 2) ≤ m + d ∧
      (q = 1 → ((O m d q).card - 1) * (q + 1) + d ≤ 3 * m)) := by
  rcases (O m d q).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · simp [h]
  have hinj : ∀ p ∈ O m d q, ∀ p' ∈ O m d q, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hp').2
    refine Prod.ext h (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) ?_)
    rw [h] at h1
    simp only [Nat.succ_eq_add_one]
    linarith
  have hx : ∀ p ∈ O m d q, p.1 + d = (q + 1) * (p.1 + p.2) := by
    intro p hp; have := (mem_filter.1 hp).2; linarith
  have hmod : ∀ p ∈ O m d q, ∀ p' ∈ O m d q, p.1 ≡ p'.1 [MOD q + 1] := by
    intro p hp p' hp'
    refine Nat.ModEq.add_right_cancel' d ?_
    rw [hx p hp, hx p' hp']
    exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)).symm
  have h1 := card_ap (A := O m d q) (lo := 2) (hi := m) (k := q + 1) Prod.fst
    (fun p hp ↦ (mem_pairs.1 (mem_filter.1 hp).1).1) hinj hmod
  have h2 := card_ap (A := O m d q) (lo := (q + 1) * (m + 2) - d) (hi := m) (k := q + 1)
    Prod.fst (fun p hp ↦ by
      have h3 := mem_pairs.1 (mem_filter.1 hp).1
      have h4 := hx p hp
      have h5 := Nat.mul_le_mul_left (q + 1) h3.2.2
      omega) hinj hmod
  rcases h1 with h1 | h1
  · exact Or.inl h1
  rcases h2 with h2 | h2
  · exact Or.inl h2
  refine Or.inr ⟨h1, ?_, by omega, ?_⟩
  · have h3 := mem_pairs.1 (mem_filter.1 hp₀).1
    rw [(mem_filter.1 hp₀).2]
    have : q * (p₀.1 + p₀.2) ≤ q * (2 * m) := Nat.mul_le_mul_left _ (by omega)
    linarith [h3.2.1.2]
  · rintro rfl
    have h3 := card_ap (A := O m d 1) (lo := d - 2 * m) (hi := m) (k := 1 + 1) Prod.fst
      (fun p hp ↦ by
        have h3 := mem_pairs.1 (mem_filter.1 hp).1
        have h4 := hx p hp
        omega) hinj hmod
    have h4 := hx p₀ hp₀
    have h5 := mem_pairs.1 (mem_filter.1 hp₀).1
    have h6 := card_pos.2 ⟨p₀, hp₀⟩
    omega

/-! ### The overlap bound -/

open Classical in
/-- The overlap at distance `d`, split into pairs and slots of gap `m + 1`. -/
lemma T_le (m r d : ℕ) : (pat m r).T d ≤
    ((pairs m).filter fun p ↦ ∃ q, d = q * (p.1 + p.2) ∨ d = q * (p.1 + p.2) + p.2).card +
      if m + 1 ∣ d then r else 0 := by
  rw [Pattern.T, card_filter, Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · rw [card_filter, ← Finset.sum_coe_sort (pairs m)]
    refine sum_le_sum fun p _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.exists h2
    · exact Nat.zero_le _
    · exact le_rfl
  · split_ifs with h
    · refine (sum_le_card_nsmul _ _ 1 fun i _ ↦ by split_ifs <;> simp).trans (by simp)
    · refine (sum_eq_zero fun i _ ↦ ite_eq_right fun hh ↦ h ?_).le
      obtain ⟨q, hq | hq⟩ := hh.exists
      · exact ⟨2 * q, by rw [hq]; simp only [pat, Sum.map_inr, Sum.elim_inr, id]; ring⟩
      · exact ⟨2 * q + 1, by rw [hq]; simp only [pat, Sum.map_inr, Sum.elim_inr, id]; ring⟩

/-- Beyond distance `m + 1` the pairs are counted by `E` and `O` with `1 ≤ q ≤ d / (m + 2)`. -/
lemma T_le_sum {m r d : ℕ} (hd : m < d) : (pat m r).T d ≤
    ∑ q ∈ Icc 1 (d / (m + 2)), ((E m d q).card + (O m d q).card) +
      if m + 1 ∣ d then r else 0 := by
  classical
  refine (T_le m r d).trans (Nat.add_le_add_right ?_ _)
  refine (card_le_card (t := (Icc 1 (d / (m + 2))).biUnion fun q ↦ E m d q ∪ O m d q) ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun q _ ↦ card_union_le _ _))
  intro p hp
  obtain ⟨hp, q, hq⟩ := mem_filter.1 hp
  have h := mem_pairs.1 hp
  have hq0 : q ≠ 0 := by rintro rfl; omega
  have hle : q * (m + 2) ≤ d :=
    (Nat.mul_le_mul_left q h.2.2).trans (by omega)
  rw [mem_biUnion]
  refine ⟨q, mem_Icc.2 ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).2 hle⟩, mem_union.2 ?_⟩
  exact hq.imp (fun h ↦ mem_filter.2 ⟨hp, h⟩) fun h ↦ mem_filter.2 ⟨hp, h⟩

/-- Up to distance `m` a colour repeats only as its next visit. -/
lemma T_lt_small {m r d : ℕ} (h1 : 1 ≤ d) (hd : d ≤ m) : (pat m r).T d < d := by
  classical
  have h := T_le m r d
  rw [ite_eq_right (fun h ↦ by have := Nat.le_of_dvd h1 h; omega)] at h
  refine lt_of_le_of_lt h ?_
  have hsub : ((pairs m).filter fun p ↦ ∃ q, d = q * (p.1 + p.2) ∨ d = q * (p.1 + p.2) + p.2) ⊆
      (Icc (m + 2 - d) m).image fun x ↦ (x, d) := by
    intro p hp
    obtain ⟨hp, q, hq⟩ := mem_filter.1 hp
    have h := mem_pairs.1 hp
    have hq0 : q = 0 := by
      by_contra hne
      have : 1 * (p.1 + p.2) ≤ q * (p.1 + p.2) := Nat.mul_le_mul_right _ (by omega)
      omega
    subst hq0
    exact mem_image.2 ⟨p.1, mem_Icc.2 (by omega), Prod.ext rfl (by simp only; omega)⟩
  have := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc] at this
  omega

/-- **Overlap lemma.** From distance `m + 1` on there is one colour to spare. -/
lemma T_slack {m r d : ℕ} (hm : 2 ≤ m) (hr : r < m) (hd : m + 1 ≤ d) :
    (pat m r).T d + 2 ≤ d := by
  have h := T_le_sum (r := r) hd
  set Q := d / (m + 2) with hQ
  have hQ1 : Q * (m + 2) ≤ d := Nat.div_mul_le_self _ _
  have hQ2 : d < (Q + 1) * (m + 2) := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have hdiv : ∀ k, d = (m + 1) * k → Q ≤ 3 → k ≤ 5 := by
    intro k hk hQ3
    by_contra hk6
    have h1 : (m + 1) * 6 ≤ (m + 1) * k := Nat.mul_le_mul_left _ (by omega)
    have h2 : (Q + 1) * (m + 2) ≤ 4 * (m + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hterm : (if m + 1 ∣ d then r else 0) ≤ r := by split_ifs <;> omega
  obtain hQ4 | hQ4 : Q ≤ 3 ∨ 4 ≤ Q := by omega
  · -- at most three values of `q`
    have e1 := E_bound (m := m) (d := d) (q := 1) one_pos
    have e2 := E_bound (m := m) (d := d) (q := 2) two_pos
    have e3 := E_bound (m := m) (d := d) (q := 3) three_pos
    have o1 := O_bound (m := m) (d := d) (q := 1) one_pos
    have o2 := O_bound (m := m) (d := d) (q := 2) two_pos
    have o3 := O_bound (m := m) (d := d) (q := 3) three_pos
    simp only [forall_const, show ¬ (2 = 1) by omega, show ¬ (3 = 1) by omega, false_imp_iff,
      and_true] at o1 o2 o3
    have hdk : (¬ m + 1 ∣ d) ∨ ∃ k ≤ 5, d = (m + 1) * k := by
      by_cases hh : m + 1 ∣ d
      · obtain ⟨k, hk⟩ := hh
        exact Or.inr ⟨k, hdiv k hk hQ4, hk⟩
      · exact Or.inl hh
    clear_value Q
    interval_cases Q
    · simp only [show Icc 1 0 = ∅ from rfl, sum_empty] at h
      omega
    · simp only [Icc_self, sum_singleton] at h
      rcases hdk with hdk | ⟨k, hk5, hk⟩
      · rw [ite_eq_right hdk] at h; omega
      · interval_cases k <;> omega
    · rw [show Icc 1 2 = {1, 2} from rfl, sum_pair (by omega)] at h
      rcases hdk with hdk | ⟨k, hk5, hk⟩
      · rw [ite_eq_right hdk] at h; omega
      · interval_cases k <;> omega
    · rw [show Icc 1 3 = {1, 2, 3} from rfl, sum_insert (by simp), sum_pair (by omega)] at h
      rcases hdk with hdk | ⟨k, hk5, hk⟩
      · rw [ite_eq_right hdk] at h; omega
      · interval_cases k <;> omega
  · -- the general case
    clear hdiv
    set c := Q - Q / 2 with hc
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hE : ∑ q ∈ Icc 1 Q, (E (n + 2) d q).card ≤ c * (n + 1) := by
      refine (sum_le_sum_of_ne_zero (t := Icc (Q / 2 + 1) Q) fun q hq hne ↦ ?_).trans
        ((sum_le_card_nsmul _ _ (n + 1) fun q hq ↦ ?_).trans ?_)
      · have hq := mem_Icc.1 hq
        rcases E_bound (m := n + 2) (d := d) (q := q) (by omega) with h0 | h0
        · exact absurd h0 hne
        · refine mem_Icc.2 ⟨?_, hq.2⟩
          by_contra hlt
          have : 2 * q * (n + 2 + 2) ≤ Q * (n + 2 + 2) := Nat.mul_le_mul_right _ (by omega)
          have : 2 * q * (n + 2 + 2) = 2 * q * (n + 2) + 4 * q := by ring
          omega
      · have hq := mem_Icc.1 hq
        rcases E_bound (m := n + 2) (d := d) (q := q) (by omega) with h0 | h0 <;> omega
      · rw [Nat.card_Icc, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
    have hO : ∑ q ∈ Icc 1 Q, (O (n + 2) d q).card ≤ Q / 2 + 1 + n := by
      refine (sum_le_sum_of_ne_zero (t := Icc c Q) fun q hq hne ↦ ?_).trans
        ((sum_le_card_nsmul _ _ (1 + n / (c + 1)) fun q hq ↦ ?_).trans ?_)
      · have hq := mem_Icc.1 hq
        rcases O_bound (m := n + 2) (d := d) (q := q) (by omega) with h0 | h0
        · exact absurd h0 hne
        · refine mem_Icc.2 ⟨?_, hq.2⟩
          by_contra hlt
          have : (2 * q + 1) * (n + 2 + 2) ≤ Q * (n + 2 + 2) := Nat.mul_le_mul_right _ (by omega)
          have : (2 * q + 1) * (n + 2 + 2) = (2 * q + 1) * (n + 2) + 2 * (2 * q + 1) := by ring
          omega
      · have hq := mem_Icc.1 hq
        rcases O_bound (m := n + 2) (d := d) (q := q) (by omega) with h0 | h0
        · rw [h0]; exact Nat.zero_le _
        · have h1 : ((O (n + 2) d q).card - 1) * (c + 1) ≤ n :=
            (Nat.mul_le_mul_left _ (by omega : c + 1 ≤ q + 1)).trans (by omega)
          have := (Nat.le_div_iff_mul_le (by omega)).2 h1
          omega
      · rw [Nat.card_Icc, smul_eq_mul, mul_add, mul_one]
        have h1 : (Q + 1 - c) * (n / (c + 1)) ≤ (c + 1) * (n / (c + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 := Nat.mul_div_le n (c + 1)
        omega
    rw [sum_add_distrib] at h
    have h1 : (c + 2) * (n + 1) ≤ Q * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (c + 2) * (n + 1) = c * (n + 1) + 2 * n + 2 := by ring
    have h3 : Q * (n + 2 + 2) = Q * (n + 1) + 3 * Q := by ring
    omega

lemma T_lt {m r d : ℕ} (hm : 2 ≤ m) (hr : r < m) (hd : 1 ≤ d) : (pat m r).T d < d := by
  rcases Nat.lt_or_ge m d with h | h
  · have := T_slack hm hr h; omega
  · exact T_lt_small hd h

/-! ### The pattern is good -/

lemma pat_good {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) (h3 : 3 ≤ m ∨ 1 ≤ r) :
    (pat m r).Good (m + 2) (Sum.inl ⟨(m, m), mem_pairs.2 (by simp only; omega)⟩) where
  lt d hd := T_lt hm hr hd
  slack d hd := T_slack hm hr (by omega)
  hub := rfl
  far := by
    rintro (p | i)
    · have := mem_pairs.1 p.2; simp only [pat, Sum.elim_inl]; omega
    · simp only [pat, Sum.elim_inl, Sum.elim_inr]; omega
  conn := by
    rcases Nat.lt_or_ge 2 m with h | h
    · let e : Slot m r := Sum.inl ⟨(m - 1, m), mem_pairs.2 (by simp only; omega)⟩
      refine ⟨e, (pat m r).arr ((pat m r).dual ((pat m r).dual e)) +
        (pat m r).arr ((pat m r).dual e), ?_, Or.inl ⟨2, ?_⟩⟩
      · rw [pow_add, Equiv.Perm.mul_apply, Pattern.rot_pow_leave, Pattern.rot_pow_leave,
          (pat m r).dual_dual]
      · simp only [e, pat, Sum.map_inl, Sum.elim_inl, Prod.fst_swap, Prod.swap_swap]; omega
    · let e : Slot m r := Sum.inr ⟨0, by omega⟩
      refine ⟨e, (pat m r).arr ((pat m r).dual e), Pattern.rot_pow_leave e, Or.inr ⟨1, ?_⟩⟩
      simp [e, pat]

/-! ### Counting slots and colours -/

lemma sum_pairs (m : ℕ) (g : ℕ → ℕ) :
    ∑ p ∈ pairs m, g p.1 = ∑ x ∈ Icc 2 m, (x - 1) * g x := by
  rw [pairs, sum_filter, sum_product]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx := mem_Icc.1 hx
  simp only
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [show (Icc 2 m).filter (fun y ↦ m + 2 ≤ x + y) = Icc (m + 2 - x) m by
    ext y; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc]
  omega

lemma sum_sub_one (m : ℕ) : ∑ x ∈ Icc 2 m, (x - 1) = m.choose 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    rw [sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ' m 1, Nat.choose_one_right,
      Nat.add_sub_cancel]
    exact add_comm _ _

lemma sum_mul_sub_one (m : ℕ) : ∑ x ∈ Icc 2 m, (x - 1) * x = 2 * (m + 1).choose 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    rw [sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ' (m + 1) 2]
    have h : (m + 1) * m.choose 1 = (m + 1).choose 2 * 2 := Nat.add_one_mul_choose_eq m 1
    rw [Nat.choose_one_right] at h
    rw [Nat.add_sub_cancel]
    linarith

lemma card_slot (m r : ℕ) : Fintype.card (Slot m r) = m.choose 2 + r := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_eq_sum_ones,
    sum_pairs m fun _ ↦ 1]
  simp only [mul_one]
  rw [sum_sub_one]

/-- The number of colours is the path bound. -/
lemma card_colour (m r : ℕ) : Fintype.card (pat m r).Colour =
    ∑ i ∈ range (m + 1), (m.choose 2 + r - i.choose 2) := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  simp only [Fintype.card_fin]
  have h1 : ∑ p : {p // p ∈ pairs m}, (pat m r).arr (Sum.inl p) = 2 * (m + 1).choose 3 := by
    rw [← sum_mul_sub_one, ← sum_pairs m fun x ↦ x]
    exact sum_coe_sort (pairs m) fun p ↦ p.1
  have h2 : ∑ i : Fin r, (pat m r).arr (Sum.inr i) = r * (m + 1) := by simp [pat]
  have h3 : ∑ i ∈ range (m + 1), (m.choose 2 + r - i.choose 2) +
      ∑ i ∈ range (m + 1), i.choose 2 = (m + 1) * (m.choose 2 + r) := by
    rw [← sum_add_distrib, sum_congr rfl fun i hi ↦ Nat.sub_add_cancel
      ((Nat.choose_le_choose 2 (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans (Nat.le_add_right _ r))]
    simp
  have h4 : ∀ n, ∑ i ∈ range n, i.choose 2 = n.choose 3 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' n 2]; ring
  have h5 : (m + 1) * m.choose 2 = (m + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq m 2
  rw [h1, h2]
  rw [h4] at h3
  linarith

/-- Every `t ≥ 2` is `C(m, 2) + r` with `r < m`, and `m ≥ 3` unless `t = 2`. -/
lemma exists_repr {t : ℕ} (ht : 2 ≤ t) :
    ∃ m r, 2 ≤ m ∧ r < m ∧ (3 ≤ m ∨ 1 ≤ r) ∧ t = m.choose 2 + r := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨2, 1, by decide⟩
  | succ t _ ih =>
    obtain ⟨m, r, h1, h2, h3, rfl⟩ := ih
    rcases Nat.lt_or_ge (r + 1) m with h | h
    · exact ⟨m, r + 1, h1, h, Or.inr (by omega), rfl⟩
    · refine ⟨m + 1, 0, by omega, by omega, Or.inl (by omega), ?_⟩
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, one_add_one_eq_two]; omega

end TTone
