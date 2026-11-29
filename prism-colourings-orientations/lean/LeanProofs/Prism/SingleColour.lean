import LeanProofs.Prism.Arcs

/-!
# Stanley EC1 supplement 4.7(b): good rings of one colour (paper, Lemma on arcs, part 4)

* `sum_rungWeights`: the parity count of Lemma 2 with general weights: summing `∏ (A if r i = r (i+1) else B)` over
  the orientations `r` of the `n`-cycle gives `(A + B)^n + (A - B)^n`.
* `allRed_iff`: a good ring is all red iff every label is allowed by its vertex (a vertex with no arrow in is `H`,
  one with no arrow out is `N`, a pass-through vertex is `H` or `N`) and some label is `H`. The converse direction is
  the paper's "every vertex can be traced backwards to an `H`".
* `card_allRed`: there are `3^n - 1` all-red good rings: `∑ 2^(pass-through) = 3^n + 1`, less the two orientations
  round the cycle labelled all `N`.
* `card_allBlue`: the same for blue, by reversing every arrow and exchanging `H` and `L`.
* `not_allGrey`: no good ring is all grey.
-/

namespace Prism

open Finset Relation

variable {n : ℕ}

/-! ### The parity count with general weights -/

theorem sum_rungWeights (hn : 0 < n) (A B : ℕ) :
    ((∑ r : Fin n → Bool, ∏ i, (if r i = r (nxt hn i) then A else B) : ℕ) : ℤ) =
      ((A : ℤ) + B) ^ n + ((A : ℤ) - B) ^ n := by
  set G : (Fin n → Bool) → ℕ := fun δ => ∏ i, if δ i = true then B else A
  have h1 : (∑ r : Fin n → Bool, ∏ i, (if r i = r (nxt hn i) then A else B)) =
      ∑ r : Fin n → Bool, G (delta hn r) := by
    refine Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_
    have e : ∀ a b : Bool, (if a = b then A else B) = if (a != b) = true then B else A := by
      intro a b; cases a <;> cases b <;> rfl
    exact e _ _
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := delta hn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have h2 : ∀ δ : Fin n → Bool, (∑ r ∈ Finset.univ.filter fun r => delta hn r = δ, G (delta hn r)) =
      (if par δ n = false then 2 else 0) * G δ := by
    intro δ
    rw [Finset.sum_congr rfl (g := fun _ => G δ) (fun r hr => by rw [(Finset.mem_filter.1 hr).2]),
      Finset.sum_const, card_fibre, smul_eq_mul]
  simp only [h2]
  have hall : (∑ δ : Fin n → Bool, (G δ : ℤ)) = ((A : ℤ) + B) ^ n := by
    have := (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset Bool))
      (f := fun _ (b : Bool) => (if b = true then (B : ℤ) else A))).symm
    rw [Fintype.piFinset_univ] at this
    have e : ∀ δ : Fin n → Bool, (G δ : ℤ) = ∏ i, (if δ i = true then (B : ℤ) else A) := by
      intro δ; simp only [G, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun δ _ => e δ, this]; simp [Fintype.sum_bool, add_comm]
  have hsign : (∑ δ : Fin n → Bool, (-1 : ℤ) ^ (chg δ n) * G δ) = ((A : ℤ) - B) ^ n := by
    have := (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset Bool))
      (f := fun _ (b : Bool) => (if b = true then -(B : ℤ) else A))).symm
    rw [Fintype.piFinset_univ] at this
    have hterm : ∀ δ : Fin n → Bool,
        (-1 : ℤ) ^ (chg δ n) * G δ = ∏ i, (if δ i = true then -(B : ℤ) else A) := by
      intro δ
      rw [chg_full, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
      simp only [G, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun δ _ => hterm δ, this]; simp [Fintype.sum_bool, sub_eq_add_neg, add_comm]
  have hpar : ∀ δ : Fin n → Bool, (if par δ n = false then (2 : ℤ) else 0) = 1 + (-1) ^ (chg δ n) := by
    intro δ
    unfold par
    rcases Nat.even_or_odd (chg δ n) with he | ho
    · rw [he.neg_one_pow]; have : chg δ n % 2 = 0 := Nat.even_iff.1 he; simp [this]
    · rw [ho.neg_one_pow]; have : chg δ n % 2 = 1 := Nat.odd_iff.1 ho; simp [this]
  push_cast
  rw [Finset.sum_congr rfl fun δ _ => by rw [hpar δ]]
  rw [Finset.sum_congr rfl fun δ _ => (add_mul (1 : ℤ) _ _), Finset.sum_add_distrib]
  simp only [one_mul]
  rw [hall, hsign]

/-! ### All-red good rings -/

variable (hn : 0 < n)

/-- The labels a vertex of an all-red ring may carry, given its left edge `a` (`U` = in) and right edge `b`
(`U` = out): `H` or `N` when it passes the arrow on, `H` when nothing comes in, `N` when nothing goes out. -/
def allowedR (a b : Bool) : Finset Lab := if a = b then {.H, .N} else if a = false then {.H} else {.N}

/-- The rules of an all-red ring. -/
def AllRed (r : Fin n → Bool) (lab : Fin n → Lab) : Prop :=
  (∀ j, lab j ∈ allowedR (r j) (r (nxt hn j))) ∧ ∃ j, lab j = .H

instance (r : Fin n → Bool) (lab : Fin n → Lab) : Decidable (AllRed hn r lab) := by
  unfold AllRed; infer_instance

variable {hn}

lemma notL_of_allowed {a b : Bool} {l : Lab} (h : l ∈ allowedR a b) : l ≠ .L := by
  unfold allowedR at h; split_ifs at h <;> simp at h <;> rcases h with rfl | rfl <;> simp

lemma iterate_reach_right {r : Fin n → Bool} (hr : ∀ i, r i = true) (a : Fin n) :
    ∀ k, ReflTransGen (rarc hn r) a ((nxt hn)^[k] a)
  | 0 => ReflTransGen.refl
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (iterate_reach_right hr a k).tail (rarc_right _ (hr _))

lemma iterate_reach_left {r : Fin n → Bool} (hr : ∀ i, r i = false) (a : Fin n) :
    ∀ k, ReflTransGen (rarc hn r) a ((prv hn)^[k] a)
  | 0 => ReflTransGen.refl
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (iterate_reach_left hr a k).tail (rarc_left' _ (hr _))

/-- In an all-red ring every vertex can be traced backwards to an `H`. -/
lemma isRed_of_allRed {r : Fin n → Bool} {lab : Fin n → Lab} (h : AllRed hn r lab) (j : Fin n) :
    isRed hn r lab j := by
  have hsrc : ∀ i, r i = false → r (nxt hn i) = true → lab i = .H := by
    intro i h1 h2; have := h.1 i; rw [h1, h2] at this; simpa [allowedR] using this
  by_cases hc : ∃ i i', r i ≠ r i'
  · -- going left along arrows that point right, or right along arrows that point left, ends at a source
    have hL : ∀ d j, r j = true → r ((prv hn)^[d] j) = false → isRed hn r lab j := by
      intro d
      induction d with
      | zero => intro j h1 h2; simp at h2; rw [h1] at h2; exact absurd h2 (by decide)
      | succ d ih =>
        intro j h1 h2
        refine isRed_step (rarc_left _ h1) ?_
        cases hp : r (prv hn j)
        · exact ⟨prv hn j, hsrc _ hp (by rw [nxt_prv]; exact h1), ReflTransGen.refl⟩
        · exact ih (prv hn j) hp h2
    have hR : ∀ d j, r j = false → r ((nxt hn)^[d] j) = true → isRed hn r lab j := by
      intro d
      induction d with
      | zero => intro j h1 h2; simp at h2; rw [h1] at h2; exact absurd h2 (by decide)
      | succ d ih =>
        intro j h1 h2
        cases hq : r (nxt hn j)
        · exact isRed_step (rarc_right' _ hq) (ih (nxt hn j) hq h2)
        · exact ⟨j, hsrc _ h1 hq, ReflTransGen.refl⟩
    obtain ⟨i, i', hii⟩ := hc
    cases hj : r j
    · obtain ⟨t, ht⟩ : ∃ t, r t = true := by
        cases hi : r i
        · exact ⟨i', by rw [hi] at hii; cases hi' : r i' <;> simp_all⟩
        · exact ⟨i, hi⟩
      obtain ⟨k, hk⟩ := exists_iter hn t j
      exact hR k j hj (by rw [hk]; exact ht)
    · obtain ⟨t, ht⟩ : ∃ t, r t = false := by
        cases hi : r i
        · exact ⟨i, hi⟩
        · exact ⟨i', by rw [hi] at hii; cases hi' : r i' <;> simp_all⟩
      obtain ⟨k, hk⟩ := exists_iter hn j t
      have hk' : (prv hn)^[k] j = t := by rw [← hk, iterate_prv_nxt]
      exact hL k j hj (by rw [hk']; exact ht)
  · -- the arrows go round the cycle: everything is reachable from the `H`
    push Not at hc
    obtain ⟨a, ha⟩ := h.2
    cases hr : r a
    · have hall : ∀ i, r i = false := fun i => by rw [hc i a, hr]
      obtain ⟨k, hk⟩ := exists_iter hn a j
      have hk' : (prv hn)^[k] a = j := by rw [← hk, iterate_prv_nxt]
      exact ⟨a, ha, hk' ▸ iterate_reach_left hall a k⟩
    · have hall : ∀ i, r i = true := fun i => by rw [hc i a, hr]
      obtain ⟨k, hk⟩ := exists_iter hn j a
      exact ⟨a, ha, hk ▸ iterate_reach_right hall a k⟩

/-- **All-red good rings are described by their labels.** -/
theorem allRed_iff (r : Fin n → Bool) (lab : Fin n → Lab) :
    (Good hn r lab ∧ ∀ v, colour hn r lab v = .red) ↔ AllRed hn r lab := by
  constructor
  · rintro ⟨hg, hc⟩
    have hred : ∀ v, isRed hn r lab v := fun v => colour_red_iff.1 (hc v)
    have hnL : ∀ v, lab v ≠ .L := fun v hv => not_red_blue hg (hred v) ⟨v, hv, ReflTransGen.refl⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hg.1 j
      cases hr : r j <;> cases hq : r (nxt hn j)
      · simp only [allowedR, ite_true]; have := hnL j; revert this; cases lab j <;> simp
      · -- nothing comes in: the vertex is its own `H`
        simp only [allowedR, Bool.false_eq_true, ite_false, ite_true, Finset.mem_singleton]
        obtain ⟨a, ha, haj⟩ := hred j
        rcases haj.cases_tail with e | ⟨b, _, hb⟩
        · rw [e]; exact ha
        · rcases hb with ⟨_, h2⟩ | ⟨e, h2⟩
          · rw [hr] at h2; exact absurd h2 (by decide)
          · rw [e, hq] at h2; exact absurd h2 (by decide)
      · simp only [allowedR, Bool.true_eq_false, ite_false, Finset.mem_singleton]
        have := hnL j; rw [hr, hq] at h1; revert this h1; cases lab j <;> simp
      · simp only [allowedR, ite_true]; have := hnL j; revert this; cases lab j <;> simp
    · obtain ⟨a, ha, _⟩ := hred ⟨0, hn⟩; exact ⟨a, ha⟩
  · intro h
    have hnL : ∀ v, lab v ≠ .L := fun v => notL_of_allowed (h.1 v)
    refine ⟨⟨fun i ⟨hH, h1, h2⟩ => ?_, fun i ⟨hL, _⟩ => hnL i hL, ?_, ?_⟩, fun v => ?_⟩
    · have := h.1 i; rw [h1, h2, hH] at this; simp [allowedR] at this
    · obtain ⟨j, hj⟩ := h.2; exact ⟨j, by rw [hj]; decide⟩
    · rintro ⟨a, b, _, hb, _⟩; exact hnL b hb
    · exact colour_red_iff.2 (isRed_of_allRed h v)

/-! ### Counting all-red rings -/

lemma card_allowed (a b : Bool) : (allowedR a b).card = if a = b then 2 else 1 := by
  cases a <;> cases b <;> decide

lemma card_allowed_noH (a b : Bool) :
    ((allowedR a b).filter (· ≠ .H)).card = if a = false ∧ b = true then 0 else 1 := by
  cases a <;> cases b <;> decide

lemma card_allRed_fibre (r : Fin n → Bool) :
    (univ.filter fun lab : Fin n → Lab => AllRed hn r lab).card +
        ∏ i, (if r i = false ∧ r (nxt hn i) = true then 0 else 1) =
      ∏ i, (if r i = r (nxt hn i) then 2 else 1) := by
  classical
  have hall : (univ.filter fun lab : Fin n → Lab => ∀ j, lab j ∈ allowedR (r j) (r (nxt hn j))) =
      Fintype.piFinset fun j => allowedR (r j) (r (nxt hn j)) := by
    ext lab; simp [Fintype.mem_piFinset]
  have hnoH : ((univ.filter fun lab : Fin n → Lab => ∀ j, lab j ∈ allowedR (r j) (r (nxt hn j))).filter
      fun lab => ¬ ∃ j, lab j = .H) =
      Fintype.piFinset fun j => (allowedR (r j) (r (nxt hn j))).filter (· ≠ .H) := by
    ext lab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, not_exists]
    exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun lab : Fin n → Lab => ∀ j, lab j ∈ allowedR (r j) (r (nxt hn j)))
    (fun lab => ∃ j, lab j = .H)
  rw [hnoH, Fintype.card_piFinset, hall, Fintype.card_piFinset] at hsplit
  simp only [card_allowed, card_allowed_noH] at hsplit
  have hA : (univ.filter fun lab : Fin n → Lab => AllRed hn r lab) =
      (Fintype.piFinset fun j => allowedR (r j) (r (nxt hn j))).filter fun lab => ∃ j, lab j = .H := by
    ext lab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]; exact Iff.rfl
  rw [hA]
  convert hsplit using 3

/-- A cycle orientation with no source goes round the cycle. -/
lemma noSource_iff (r : Fin n → Bool) :
    (∀ i, ¬ (r i = false ∧ r (nxt hn i) = true)) ↔ (r = fun _ => true) ∨ (r = fun _ => false) := by
  constructor
  · intro h
    by_cases hf : ∃ i, r i = false
    · obtain ⟨i, hi⟩ := hf
      right; funext j
      exact spread_right hn (P := fun x => r x = false) hi
        (fun x hx => by have := h x; cases hq : r (nxt hn x) <;> simp_all) j
    · push Not at hf; left; funext j; simpa using hf j
  · rintro (rfl | rfl) <;> simp

theorem card_allRed (hn : 0 < n) :
    (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => AllRed hn p.1 p.2).card + 1 = 3 ^ n := by
  classical
  have e1 : (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => AllRed hn p.1 p.2).card =
      ∑ r : Fin n → Bool, (univ.filter fun lab : Fin n → Lab => AllRed hn r lab).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]
  have e2 : (∑ r : Fin n → Bool, ∏ i, (if r i = false ∧ r (nxt hn i) = true then 0 else 1 : ℕ)) = 2 := by
    have : ∀ r : Fin n → Bool, (∏ i, (if r i = false ∧ r (nxt hn i) = true then 0 else 1 : ℕ)) =
        if (∀ i, ¬ (r i = false ∧ r (nxt hn i) = true)) then 1 else 0 := by
      intro r
      split_ifs with h
      · exact Finset.prod_eq_one fun i _ => by rw [ite_eq_right_iff.2 fun hc => absurd hc (h i)]
      · push Not at h; obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_boole]
    have hne : (fun _ : Fin n => true) ≠ fun _ => false := fun h => by
      have := congrFun h ⟨0, hn⟩; simp at this
    rw [show (univ.filter fun r : Fin n → Bool => ∀ i, ¬ (r i = false ∧ r (nxt hn i) = true)) =
        {fun _ => true, fun _ => false} by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]; exact noSource_iff r]
    rw [Finset.card_pair hne]; rfl
  have e3 := sum_rungWeights hn 2 1
  have e3' : ((∑ r : Fin n → Bool, ∏ i, (if r i = r (nxt hn i) then 2 else 1 : ℕ) : ℕ) : ℤ) = 3 ^ n + 1 := by
    rw [e3]; norm_num
  have e4 : ∑ r : Fin n → Bool, (univ.filter fun lab : Fin n → Lab => AllRed hn r lab).card +
      ∑ r : Fin n → Bool, ∏ i, (if r i = false ∧ r (nxt hn i) = true then 0 else 1 : ℕ) =
      ∑ r : Fin n → Bool, ∏ i, (if r i = r (nxt hn i) then 2 else 1 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => card_allRed_fibre (hn := hn) r
  rw [e2] at e4
  rw [e1]
  have h' : ((∑ r : Fin n → Bool, (univ.filter fun lab : Fin n → Lab => AllRed hn r lab).card : ℕ) : ℤ) + 1 =
      3 ^ n := by
    have : ((∑ r : Fin n → Bool, (univ.filter fun lab : Fin n → Lab => AllRed hn r lab).card : ℕ) : ℤ) + 2 =
        3 ^ n + 1 := by rw [← e3']; exact_mod_cast e4
    linarith
  exact_mod_cast h'

/-! ### All blue: reverse every arrow and exchange `H` and `L` -/

/-- Exchange `H` and `L`. -/
def flipL : Lab → Lab
  | .H => .L
  | .N => .N
  | .L => .H

lemma flipL_flipL (l : Lab) : flipL (flipL l) = l := by cases l <;> rfl

lemma rarc_flip (r : Fin n → Bool) : rarc hn (fun i => !r i) = Function.swap (rarc hn r) := by
  funext a b; apply propext
  simp only [rarc, Function.swap, Bool.not_eq_true', Bool.not_eq_false']
  tauto

lemma isRed_flip (r : Fin n → Bool) (lab : Fin n → Lab) (v : Fin n) :
    isRed hn (fun i => !r i) (fun i => flipL (lab i)) v ↔ isBlue hn r lab v := by
  unfold isRed isBlue
  rw [rarc_flip]
  refine exists_congr fun a => and_congr ?_ reflTransGen_swap
  cases h : lab a <;> simp [flipL, h]

lemma good_flip (r : Fin n → Bool) (lab : Fin n → Lab) :
    Good hn (fun i => !r i) (fun i => flipL (lab i)) ↔ Good hn r lab := by
  unfold Good
  rw [rarc_flip]
  have hH : ∀ l, flipL l = .H ↔ l = .L := fun l => by cases l <;> simp [flipL]
  have hL : ∀ l, flipL l = .L ↔ l = .H := fun l => by cases l <;> simp [flipL]
  have hN : ∀ l, flipL l ≠ .N ↔ l ≠ .N := fun l => by cases l <;> simp [flipL]
  simp only [hH, hL, hN, Bool.not_eq_true', Bool.not_eq_false', reflTransGen_swap]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, h3, fun ⟨a, b, ha, hb, hab⟩ => h4 ⟨b, a, hb, ha, hab⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, h3, fun ⟨a, b, ha, hb, hab⟩ => h4 ⟨b, a, hb, ha, hab⟩⟩

lemma allBlue_iff_flip (r : Fin n → Bool) (lab : Fin n → Lab) :
    (Good hn r lab ∧ ∀ v, colour hn r lab v = .blue) ↔
      (Good hn (fun i => !r i) (fun i => flipL (lab i)) ∧
        ∀ v, colour hn (fun i => !r i) (fun i => flipL (lab i)) v = .red) := by
  rw [good_flip]
  constructor
  · rintro ⟨hg, hc⟩
    exact ⟨hg, fun v => colour_red_iff.2 ((isRed_flip r lab v).2 ((colour_blue_iff hg).1 (hc v)))⟩
  · rintro ⟨hg, hc⟩
    exact ⟨hg, fun v => (colour_blue_iff hg).2 ((isRed_flip r lab v).1 (colour_red_iff.1 (hc v)))⟩

open Classical in
theorem card_allBlue (hn : 0 < n) :
    (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) =>
      Good hn p.1 p.2 ∧ ∀ v, colour hn p.1 p.2 v = .blue).card + 1 = 3 ^ n := by
  rw [← card_allRed hn]
  congr 1
  let F : (Fin n → Bool) × (Fin n → Lab) → (Fin n → Bool) × (Fin n → Lab) :=
    fun p => (fun i => !p.1 i, fun i => flipL (p.2 i))
  refine Finset.card_nbij' F F ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact (allRed_iff _ _).1 ((allBlue_iff_flip _ _).1 hp)
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    have := (allRed_iff _ _).2 hp
    rw [allBlue_iff_flip]
    simp only [F, Bool.not_not, flipL_flipL]; exact this
  · intro p _; simp [F, flipL_flipL]
  · intro p _; simp [F, flipL_flipL]

/-- **No good ring is all grey.** -/
theorem not_allGrey (r : Fin n → Bool) (lab : Fin n → Lab) (hg : Good hn r lab) :
    ¬ ∀ v, colour hn r lab v = .grey := by
  intro hc
  obtain ⟨i, hi⟩ := hg.2.2.1
  have := colour_grey_iff.1 (hc i)
  cases h : lab i
  · exact this.1 ⟨i, h, ReflTransGen.refl⟩
  · exact hi h
  · exact this.2 ⟨i, h, ReflTransGen.refl⟩

end Prism
