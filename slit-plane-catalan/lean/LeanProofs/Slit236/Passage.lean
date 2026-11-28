import LeanProofs.Slit236.Shuffle

/-!
# Stanley's Problems 236–237: irreducible pieces of paths on a line (Lemma 5, the return counts)

Steps are `±1` (`pm`). A Dyck path is a balanced word (`Bal pm`), a bridge a word of increment `0`, and a *forest
code* with `k` trees a word of increment `-k` whose proper prefixes stay above `-k` (preorder, `+1` for an internal
vertex and `-1` for a leaf). Every word that goes below `0` is `A ++ false :: B` with `A` a Dyck path, uniquely
(`fp_unique`, `fp_exists`: the first passage to `-1`). Splitting off one irreducible piece at a time:

* a Dyck path with `k+1` returns is `true :: A ++ false :: B` with `B` a Dyck path with `k` returns;
* a bridge with `k+1` returns starting upwards is the same with `B` a bridge, and the reflection `map not` swaps the
  bridges starting upwards and downwards;
* a forest code with `k+1` trees is `A ++ false :: B` with `B` a forest code with `k` trees: removing the first and
  last step of each irreducible piece of a Dyck path leaves the forest.

So `|BR n k| = 2^k |DPk n k|` (**`card_BR`**: each irreducible piece is optionally reflected) and
`|DPk (n + k) k| = |KC n k|` (**`card_DPk`**: Dyck paths with `k` returns and forests of `k` trees).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

/-- Steps `±1`. -/
def pm (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma pm_true : pm true = 1 := rfl
@[simp] lemma pm_false : pm false = -1 := rfl

section Gen

variable {γ : Type*} (f : γ → ℤ)

/-- The number of times `t < |w|` at height `c`. -/
def zc (c : ℤ) (w : List γ) : ℕ := ((range w.length).filter fun t => inc f (w.take t) = c).card

variable {f}

lemma zeros_eq_zc (w : List γ) : zeros f w = zc f 0 w := rfl

lemma inc_cons (a : γ) (l : List γ) : inc f (a :: l) = f a + inc f l := by simp [inc]

lemma zc_nil (c : ℤ) : zc f c ([] : List γ) = 0 := by simp [zc]

lemma zc_cons (c : ℤ) (a : γ) (l : List γ) :
    zc f c (a :: l) = (if c = 0 then 1 else 0) + zc f (c - f a) l := by
  unfold zc
  rw [Finset.card_filter, Finset.card_filter, List.length_cons, Finset.sum_range_succ']
  simp only [List.take_succ_cons, inc_cons, List.take_zero, inc_nil]
  rw [add_comm]
  congr 1
  · by_cases h : c = 0
    · simp [h]
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : f a + inc f (l.take t) = c
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (by intro h'; exact h (by linarith))]

lemma zc_append (l₂ : List γ) : ∀ (c : ℤ) (l₁ : List γ), zc f c (l₁ ++ l₂) = zc f c l₁ + zc f (c - inc f l₁) l₂
  | c, [] => by simp [zc_nil, inc_nil]
  | c, a :: l₁ => by
    rw [List.cons_append, zc_cons, zc_cons, zc_append l₂ (c - f a) l₁, inc_cons]
    ring_nf

lemma zc_le_length (c : ℤ) (w : List γ) : zc f c w ≤ w.length := by
  unfold zc; exact (Finset.card_filter_le _ _).trans (by simp)

lemma zc_of_bal {A : List γ} (h : Bal f A) {c : ℤ} (hc : c < 0) : zc f c A = 0 := by
  unfold zc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht; linarith [h.1 t]

end Gen

/-! ### The first passage to `-1` -/

lemma inc_take_le {A B : List Bool} {t : ℕ} (ht : t ≤ A.length) : (A ++ B).take t = A.take t := by
  rw [List.take_append, show t - A.length = 0 by omega, List.take_zero, List.append_nil]

lemma inc_take_split {A B : List Bool} (hA : inc pm A = 0) (s : ℕ) :
    inc pm ((A ++ false :: B).take (A.length + 1 + s)) = -1 + inc pm (B.take s) := by
  rw [List.take_append, List.take_of_length_le (by omega), show A.length + 1 + s - A.length = s + 1 by omega,
    List.take_succ_cons, inc_append, inc_cons, hA]
  simp

lemma inc_split {A B : List Bool} (hA : inc pm A = 0) : inc pm (A ++ false :: B) = -1 + inc pm B := by
  rw [inc_append, inc_cons, hA]; simp

/-- **The first passage to `-1` is unique.** -/
lemma fp_unique {A A' B B' : List Bool} (hA : Bal pm A) (hA' : Bal pm A')
    (e : A ++ false :: B = A' ++ false :: B') : A = A' ∧ B = B' := by
  have key : ∀ {A A' B B' : List Bool}, Bal pm A → Bal pm A' → A ++ false :: B = A' ++ false :: B' →
      ¬ A.length < A'.length := by
    intro A A' B B' hA hA' e hlt
    have h1 := inc_take_split (B := B) hA.2 0
    rw [e, add_zero, inc_take_le (by omega)] at h1
    have := hA'.1 (A.length + 1)
    simp only [List.take_zero, inc_nil, add_zero] at h1
    linarith
  have hl : A.length = A'.length := by
    have := key hA hA' e; have := key hA' hA e.symm; omega
  obtain ⟨h1, h2⟩ := List.append_inj e hl
  exact ⟨h1, List.cons_injective h2⟩

/-- **Every word that goes below `0` passes `-1` first after a Dyck path.** -/
lemma fp_exists {x : List Bool} (h : ∃ t, inc pm (x.take t) < 0) : ∃ A B, Bal pm A ∧ x = A ++ false :: B := by
  classical
  set t := Nat.find h with ht
  have hspec : inc pm (x.take t) < 0 := Nat.find_spec h
  have hmin : ∀ j < t, 0 ≤ inc pm (x.take j) := fun j hj => not_lt.1 (Nat.find_min h hj)
  have ht0 : t ≠ 0 := by intro h0; rw [h0] at hspec; simp [inc] at hspec
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h0 := hmin s (by omega)
  have hlen : s < x.length := by
    by_contra hc
    rw [hs, List.take_of_length_le (by omega)] at hspec
    rw [List.take_of_length_le (by omega)] at h0
    linarith
  have hx : x = x.take s ++ x[s] :: x.drop (s + 1) := by
    rw [← List.drop_eq_getElem_cons hlen, List.take_append_drop]
  have hstep : inc pm (x.take (s + 1)) = inc pm (x.take s) + pm x[s] := by
    conv_lhs => rw [hx]
    rw [List.take_append, List.take_of_length_le (by simp), List.length_take, min_eq_left hlen.le,
      show s + 1 - s = 1 by omega, List.take_succ_cons, List.take_zero, inc_append, inc_cons, inc_nil, add_zero]
  rw [hs, hstep] at hspec
  have hxs : x[s] = false := by
    cases hb : x[s]
    · rfl
    · rw [hb, pm_true] at hspec; linarith
  rw [hxs, pm_false] at hspec
  refine ⟨x.take s, x.drop (s + 1), ⟨fun j => ?_, by linarith⟩, by rw [← hxs]; exact hx⟩
  rw [List.take_take]
  exact hmin _ (by omega)

/-! ### The three families and their splits -/

open Classical in
/-- Dyck paths of length `n`. -/
noncomputable def DP (n : ℕ) : Finset (List Bool) := (AW Bool n).filter (Bal pm)

open Classical in
/-- Dyck paths of length `n` with `k` returns. -/
noncomputable def DPk (n k : ℕ) : Finset (List Bool) := (DP n).filter fun x => zeros pm x = k

/-- Bridges of length `n` with `k` returns. -/
def BR (n k : ℕ) : Finset (List Bool) := (CW pm n).filter fun x => zeros pm x = k

/-- Forest codes of length `n` with `k` trees. -/
def KC (n k : ℕ) : Finset (List Bool) :=
  (AW Bool n).filter fun x => inc pm x = -(k : ℤ) ∧ ∀ t < n, -(k : ℤ) < inc pm (x.take t)

lemma mem_DP {n : ℕ} {x : List Bool} : x ∈ DP n ↔ x.length = n ∧ Bal pm x := by
  classical
  rw [DP, Finset.mem_filter, mem_AW]

lemma mem_DPk {n k : ℕ} {x : List Bool} : x ∈ DPk n k ↔ x.length = n ∧ Bal pm x ∧ zeros pm x = k := by
  classical
  rw [DPk, Finset.mem_filter, mem_DP, and_assoc]

lemma mem_BR {n k : ℕ} {x : List Bool} : x ∈ BR n k ↔ x.length = n ∧ inc pm x = 0 ∧ zeros pm x = k := by
  rw [BR, Finset.mem_filter, mem_CW, and_assoc]

lemma mem_KC {n k : ℕ} {x : List Bool} : x ∈ KC n k ↔
    x.length = n ∧ inc pm x = -(k : ℤ) ∧ ∀ t < n, -(k : ℤ) < inc pm (x.take t) := by
  rw [KC, Finset.mem_filter, mem_AW]

/-- Words `A ++ false :: B` of length `n` with `A` a Dyck path and `B ∈ R`. -/
noncomputable def splitSet (R : ℕ → Finset (List Bool)) (n : ℕ) : Finset (List Bool) :=
  ((range n).sigma fun a => DP a ×ˢ R (n - 1 - a)).image fun p => p.2.1 ++ false :: p.2.2

lemma mem_splitSet {R : ℕ → Finset (List Bool)} {n : ℕ} {x : List Bool} :
    x ∈ splitSet R n ↔ ∃ A B, Bal pm A ∧ A.length < n ∧ B ∈ R (n - 1 - A.length) ∧ x = A ++ false :: B := by
  simp only [splitSet, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_DP]
  constructor
  · rintro ⟨⟨a, A, B⟩, ⟨ha, ⟨hl, hA⟩, hB⟩, rfl⟩
    exact ⟨A, B, hA, by rw [hl]; exact ha, by rw [hl]; exact hB, rfl⟩
  · rintro ⟨A, B, hA, hl, hB, rfl⟩
    exact ⟨⟨A.length, A, B⟩, ⟨hl, ⟨rfl, hA⟩, hB⟩, rfl⟩

lemma card_splitSet (R : ℕ → Finset (List Bool)) (n : ℕ) :
    (splitSet R n).card = ∑ a ∈ range n, (DP a).card * (R (n - 1 - a)).card := by
  rw [splitSet, Finset.card_image_of_injOn, Finset.card_sigma]
  · simp only [Finset.card_product]
  · rintro ⟨a, A, B⟩ h ⟨a', A', B'⟩ h' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio, Finset.coe_product,
      Set.mem_prod, Finset.mem_coe, mem_DP] at h h'
    obtain ⟨h1, h2⟩ := fp_unique h.2.1.2 h'.2.1.2 e
    subst h1 h2
    have : a = a' := h.2.1.1.symm.trans h'.2.1.1
    subst this; rfl

/-- **Forest codes with `k+1` trees**: split at the first passage to `-1`. -/
lemma KC_succ (n k : ℕ) : KC n (k + 1) = splitSet (fun j => KC j k) n := by
  ext x
  rw [mem_KC, mem_splitSet]
  constructor
  · rintro ⟨hl, hi, hp⟩
    obtain ⟨A, B, hA, rfl⟩ := fp_exists ⟨x.length, by rw [List.take_length, hi]; push_cast; linarith⟩
    simp only [List.length_append, List.length_cons] at hl
    refine ⟨A, B, hA, by omega, ?_, rfl⟩
    rw [mem_KC]
    refine ⟨by omega, ?_, fun s hs => ?_⟩
    · rw [inc_split hA.2] at hi; push_cast at hi; linarith
    · have := hp (A.length + 1 + s) (by omega)
      rw [inc_take_split hA.2] at this; push_cast at this; linarith
  · rintro ⟨A, B, hA, hlA, hB, rfl⟩
    rw [mem_KC] at hB
    obtain ⟨hlB, hiB, hpB⟩ := hB
    refine ⟨by simp; omega, by rw [inc_split hA.2, hiB]; push_cast; ring, fun t ht => ?_⟩
    by_cases h : t ≤ A.length
    · rw [inc_take_le h]; have := hA.1 t; push_cast; linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = A.length + 1 + s := ⟨t - A.length - 1, by omega⟩
      rw [inc_take_split hA.2]
      have := hpB s (by omega); push_cast; linarith

lemma KC_zero (n : ℕ) : (KC n 0).card = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨[], ?_⟩
    ext x; rw [mem_KC, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
    · rintro rfl; exact ⟨rfl, by simp [inc], fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  · rw [if_neg (Nat.succ_ne_zero n), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have := (mem_KC.1 hx).2.2 0 (Nat.succ_pos n)
    simp [inc] at this

lemma zeros_piece {A B : List Bool} (hA : Bal pm A) :
    zeros pm (true :: (A ++ false :: B)) = 1 + zeros pm B := by
  rw [zeros_eq_zc, zc_cons, if_pos rfl, pm_true, zc_append, zc_of_bal hA (by norm_num), hA.2, zc_cons,
    zeros_eq_zc]
  norm_num

lemma DPk_zero (n : ℕ) : (DPk n 0).card = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨[], ?_⟩
    ext x; rw [mem_DPk, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
    · rintro rfl; exact ⟨rfl, bal_nil, rfl⟩
  · rw [if_neg (Nat.succ_ne_zero n), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hl, -, hz⟩ := mem_DPk.1 hx
    cases x with
    | nil => simp at hl
    | cons b x => rw [zeros_eq_zc, zc_cons, if_pos rfl] at hz; omega

lemma BR_zero (n : ℕ) : (BR n 0).card = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨[], ?_⟩
    ext x; rw [mem_BR, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
    · rintro rfl; exact ⟨rfl, by simp [inc], rfl⟩
  · rw [if_neg (Nat.succ_ne_zero n), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hl, -, hz⟩ := mem_BR.1 hx
    cases x with
    | nil => simp at hl
    | cons b x => rw [zeros_eq_zc, zc_cons, if_pos rfl] at hz; omega

/-- **Dyck paths with `k+1` returns**: split off the first irreducible piece `true :: A ++ [false]`. -/
lemma DPk_succ (n k : ℕ) : DPk (n + 1) (k + 1) = (splitSet (fun j => DPk j k) n).image (List.cons true) := by
  ext x
  rw [mem_DPk, Finset.mem_image]
  constructor
  · rintro ⟨hl, hb, hz⟩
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
      rw [mem_DPk]
      simp only [List.length_cons, List.length_append] at hl
      refine ⟨by omega, ⟨fun s => ?_, ?_⟩, ?_⟩
      · have := hb.1 (A.length + 2 + s)
        rw [show A.length + 2 + s = (A.length + 1 + s) + 1 by omega, List.take_succ_cons, inc_cons,
          inc_take_split hA.2] at this
        simp at this; linarith
      · rw [inc_split hA.2] at hy; linarith
      · rw [zeros_piece hA] at hz; omega
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨A, B, hA, hlA, hB, rfl⟩ := mem_splitSet.1 hy
    obtain ⟨hlB, hbB, hzB⟩ := mem_DPk.1 hB
    refine ⟨by simp; omega, ⟨fun t => ?_, ?_⟩, by rw [zeros_piece hA, hzB]; ring⟩
    · rcases t with _ | t
      · simp [inc]
      · rw [List.take_succ_cons, inc_cons, pm_true]
        by_cases h : t ≤ A.length
        · rw [inc_take_le h]; have := hA.1 t; linarith
        · obtain ⟨s, rfl⟩ : ∃ s, t = A.length + 1 + s := ⟨t - A.length - 1, by omega⟩
          rw [inc_take_split hA.2]; have := hbB.1 s; linarith
    · rw [inc_cons, inc_split hA.2, hbB.2]; simp

lemma card_DPk_succ (n k : ℕ) :
    (DPk (n + 1) (k + 1)).card = ∑ a ∈ range n, (DP a).card * (DPk (n - 1 - a) k).card := by
  rw [DPk_succ, Finset.card_image_of_injective _ (List.cons_injective), card_splitSet]

lemma inc_map_not (x : List Bool) : inc pm (x.map not) = -inc pm x := by
  induction x with
  | nil => simp [inc]
  | cons b x ih => rw [List.map_cons, inc_cons, inc_cons, ih]; cases b <;> simp <;> ring

lemma zeros_map_not (x : List Bool) : zeros pm (x.map not) = zeros pm x := by
  unfold zeros
  rw [List.length_map]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  rw [← List.map_take, inc_map_not, neg_eq_zero]

/-- **Bridges with `k+1` returns starting upwards.** -/
lemma BR_succ_up (n k : ℕ) :
    (BR (n + 1) (k + 1)).filter (fun x => x.head? = some true) =
      (splitSet (fun j => BR j k) n).image (List.cons true) := by
  ext x
  rw [Finset.mem_filter, mem_BR, Finset.mem_image]
  constructor
  · rintro ⟨⟨hl, hi, hz⟩, hh⟩
    cases x with
    | nil => simp at hh
    | cons b y =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hy : inc pm y = -1 := by rw [inc_cons] at hi; simp at hi; linarith
      obtain ⟨A, B, hA, rfl⟩ := fp_exists ⟨y.length, by rw [List.take_length, hy]; norm_num⟩
      refine ⟨A ++ false :: B, mem_splitSet.2 ⟨A, B, hA, by simp at hl; omega, ?_, rfl⟩, rfl⟩
      rw [mem_BR]
      simp only [List.length_cons, List.length_append] at hl
      refine ⟨by omega, ?_, ?_⟩
      · rw [inc_split hA.2] at hy; linarith
      · rw [zeros_piece hA] at hz; omega
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨A, B, hA, hlA, hB, rfl⟩ := mem_splitSet.1 hy
    obtain ⟨hlB, hiB, hzB⟩ := mem_BR.1 hB
    refine ⟨⟨by simp; omega, by rw [inc_cons, inc_split hA.2, hiB]; simp, by rw [zeros_piece hA, hzB]; ring⟩, rfl⟩

lemma card_BR_succ (n k : ℕ) :
    (BR (n + 1) (k + 1)).card = 2 * ∑ a ∈ range n, (DP a).card * (BR (n - 1 - a) k).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := BR (n + 1) (k + 1))
    (fun x => x.head? = some true)
  have hdown : ((BR (n + 1) (k + 1)).filter fun x => ¬ x.head? = some true) =
      ((BR (n + 1) (k + 1)).filter fun x => x.head? = some true).image (List.map not) := by
    ext x
    simp only [Finset.mem_filter, mem_BR, Finset.mem_image]
    constructor
    · rintro ⟨⟨hl, hi, hz⟩, hh⟩
      refine ⟨x.map not, ⟨⟨by simp [hl], by rw [inc_map_not, hi, neg_zero], by rw [zeros_map_not, hz]⟩, ?_⟩,
        by simp [List.map_map, Function.comp_def]⟩
      cases x with
      | nil => simp at hl
      | cons b x => cases b <;> simp_all
    · rintro ⟨y, ⟨⟨hl, hi, hz⟩, hh⟩, rfl⟩
      refine ⟨⟨by simp [hl], by rw [inc_map_not, hi, neg_zero], by rw [zeros_map_not, hz]⟩, ?_⟩
      cases y with
      | nil => simp at hh
      | cons b y => simp at hh; subst hh; simp
  rw [← hsplit, hdown, Finset.card_image_of_injective _ (List.map_injective_iff.2 Bool.not_injective),
    BR_succ_up, Finset.card_image_of_injective _ (List.cons_injective), card_splitSet]
  ring

/-- **Each irreducible piece of a bridge is optionally reflected**: `|BR n k| = 2^k |DPk n k|`. -/
theorem card_BR (k : ℕ) : ∀ n, (BR n k).card = 2 ^ k * (DPk n k).card := by
  induction k with
  | zero => intro n; rw [BR_zero, DPk_zero]; simp
  | succ k ih =>
    intro n
    rcases n with _ | n
    · have h1 : (BR 0 (k + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hl, -, hz⟩ := mem_BR.1 hx
        rw [List.length_eq_zero_iff.1 hl] at hz; simp [zeros] at hz
      have h2 : (DPk 0 (k + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hl, -, hz⟩ := mem_DPk.1 hx
        rw [List.length_eq_zero_iff.1 hl] at hz; simp [zeros] at hz
      rw [h1, h2, mul_zero]
    · rw [card_BR_succ, card_DPk_succ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih]; ring

lemma card_DPk_lt {n k : ℕ} (h : n < k) : (DPk n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hl, -, hz⟩ := mem_DPk.1 hx
  have := zc_le_length (f := pm) 0 x
  rw [← zeros_eq_zc, hz, hl] at this; omega

/-- **Dyck paths with `k` returns and forests of `k` trees**: `|DPk (n + k) k| = |KC n k|`. -/
theorem card_DPk (k : ℕ) : ∀ n, (DPk (n + k) k).card = (KC n k).card := by
  induction k with
  | zero => intro n; rw [add_zero, DPk_zero, KC_zero]
  | succ k ih =>
    intro n
    rw [show n + (k + 1) = (n + k) + 1 by ring, card_DPk_succ, KC_succ, card_splitSet]
    rw [← Finset.sum_range_add_sum_Ico _ (show n ≤ n + k by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico n (n + k)) fun a ha => by
      rw [Finset.mem_Ico] at ha; rw [card_DPk_lt (by omega), mul_zero], add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← ih (n - 1 - a), show n + k - 1 - a = n - 1 - a + k by omega]

end Slit236
