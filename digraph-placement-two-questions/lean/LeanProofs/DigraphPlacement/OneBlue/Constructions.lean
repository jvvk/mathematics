import LeanProofs.DigraphPlacement.OneBlue.Classify

/-!
# Digraph placement, one blue vertex: the constructions

The paper's constructions, on one vertex type `CV = Option (ℕ × ℕ)`: `none` is the blue vertex
`v`, and `some (k, i)` is a red of kind `k`:

* kind 0, the set `A`: no arcs;
* kind 1, the set `B \ A`: `v → x`;
* kind 2, the red `q`: `q → v` and `q → u` for every `u` of kind 3, and `v → q` when `vq`;
* kind 3, the set `U`: `v → u`.

`Fam S a d nq t` says `S` holds `v` and `a, d, nq, t` reds of kinds 0 to 3. The three families
are `2^{-j}` and the integers (`nq = t = 0`; `fam_num`), `-m + 2^{-j}` (`vq = false`, `d = 0`,
`nq = 1`; `fam_half`) and `T(a, b, t)` (`vq = true`, `nq = 1`; `fam_sw`). Each value is proved by
induction on the numbers of reds, from `number_core` and `switch_core`.
-/

namespace DigraphPlacement

open SGame DNum

/-- Vertices: `none` is blue, `some (k, i)` is the `i`-th red of kind `k`. -/
abbrev CV := Option (ℕ × ℕ)

def cC : CV → Bool
  | none => true
  | some _ => false

def adjB (vq : Bool) : CV → CV → Bool
  | none, some p => p.1 == 1 || p.1 == 3 || (p.1 == 2 && vq)
  | some p, none => p.1 == 2
  | some p, some p' => p.1 == 2 && p'.1 == 3
  | none, none => false

def adjC (vq : Bool) (x y : CV) : Prop := adjB vq x y = true

instance (vq : Bool) : DecidableRel (adjC vq) := fun x y => by unfold adjC; infer_instance

/-- The kind of a vertex. -/
def kd (x : CV) : Option ℕ := x.map Prod.fst

/-- The number of reds of kind `k`. -/
def cnt (k : ℕ) (S : Finset CV) : ℕ := (S.filter fun x => kd x = some k).card

/-- `S` holds `v` and `a, d, nq, t` reds of kinds `0, 1, 2, 3`. -/
def Fam (S : Finset CV) (a d nq t : ℕ) : Prop :=
  none ∈ S ∧ (∀ p : ℕ × ℕ, some p ∈ S → p.1 ≤ 3) ∧
    cnt 0 S = a ∧ cnt 1 S = d ∧ cnt 2 S = nq ∧ cnt 3 S = t

lemma Fam.oneBlue {S : Finset CV} {a d nq t : ℕ} (h : Fam S a d nq t) : OneBlue cC S none :=
  ⟨h.1, rfl, fun w _ hw => by cases w with
    | none => exact absurd rfl hw
    | some p => rfl⟩

lemma noOut {vq : Bool} {p : ℕ × ℕ} (hp : p.1 ≠ 2) (w : CV) : ¬ adjC vq (some p) w := by
  cases w with
  | none => simp [adjC, adjB, hp]
  | some p' => simp [adjC, adjB, hp]

lemma move_eq_erase {vq : Bool} {S : Finset CV} {r : CV} (h : ∀ w, ¬ adjC vq r w) :
    move (adjC vq) S r = S.erase r := by
  ext w
  simp only [move, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hw, hne, -⟩; exact ⟨hne, hw⟩
  · rintro ⟨hne, hw⟩; exact ⟨hw, hne, h w⟩

lemma cnt_pos {S : Finset CV} {p : ℕ × ℕ} (hp : some p ∈ S) : 1 ≤ cnt p.1 S :=
  Finset.card_pos.2 ⟨some p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩

lemma cnt_erase {S : Finset CV} {p : ℕ × ℕ} (hp : some p ∈ S) (k : ℕ) :
    cnt k (S.erase (some p)) = if p.1 = k then cnt k S - 1 else cnt k S := by
  unfold cnt
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hp, by simp [kd, h]⟩)]
  · rw [Finset.erase_eq_of_notMem (fun hm => h (by simpa [kd] using (Finset.mem_filter.1 hm).2))]

lemma Fam.erase {S : Finset CV} {a d nq t : ℕ} (h : Fam S a d nq t) {p : ℕ × ℕ}
    (hp : some p ∈ S) :
    Fam (S.erase (some p)) (if p.1 = 0 then a - 1 else a) (if p.1 = 1 then d - 1 else d)
      (if p.1 = 2 then nq - 1 else nq) (if p.1 = 3 then t - 1 else t) := by
  obtain ⟨h0, hk, ha, hd, hq, ht⟩ := h
  refine ⟨Finset.mem_erase.2 ⟨by simp, h0⟩, fun p' hp' => hk p' (Finset.mem_of_mem_erase hp'),
    ?_, ?_, ?_, ?_⟩ <;> rw [cnt_erase hp] <;> simp [*]

/-- Kinds `0` and `2` (the latter only when `¬ vq`): what `v` leaves. -/
lemma move_none {vq : Bool} {S : Finset CV} {a d nq t : ℕ} (h : Fam S a d nq t) :
    move (adjC vq) S none =
      S.filter fun x => kd x = some 0 ∨ (vq = false ∧ kd x = some 2) := by
  ext w
  simp only [move, Finset.mem_filter]
  cases w with
  | none => simp [kd]
  | some p =>
    have := h.2.1 p
    by_cases hS : some p ∈ S
    · have h3 := this hS
      simp only [hS, true_and, ne_eq, reduceCtorEq, not_false_eq_true, adjC, adjB, kd,
        Option.map_some, Option.some.injEq]
      rcases vq <;>
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_false, Bool.and_true, Bool.false_eq_true,
          Bool.true_eq_false, and_false, or_false, true_and, false_and] <;> omega
    · simp only [hS, false_and]

/-! ### Run lengths in the families -/

/-- In a red set with no arcs inside it, Right's longest run uses every red. -/
lemma rho_indep {V : Type} [DecidableEq V] {c : V → Bool} {adj : V → V → Prop} [DecidableRel adj]
    (Y : Finset V) (hred : ∀ y ∈ Y, c y = false) (hind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ adj x y) :
    rho c adj Y = Y.card := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · rw [rho_eq]; simp
  · have hmv : move adj Y r = Y.erase r := by
      ext w
      simp only [move, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hw, hne, -⟩; exact ⟨hne, hw⟩
      · rintro ⟨hne, hw⟩; exact ⟨hw, hne, hind r hr w hw⟩
    have ih := rho_indep (Y.erase r) (fun y hy => hred y (Finset.mem_of_mem_erase hy))
      (fun x hx y hy => hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have h1 := le_rho (c := c) (adj := adj) hr (hred r hr)
    rw [hmv, ih, Finset.card_erase_of_mem hr] at h1
    have h2 := rho_le_reds (c := c) (adj := adj) Y
    have h3 : reds c Y ≤ Y.card := Finset.card_filter_le _ _
    have : 1 ≤ Y.card := Finset.card_pos.2 ⟨r, hr⟩
    omega
termination_by Y.card
decreasing_by exact Finset.card_erase_lt_of_mem hr

lemma card_filter_two {S : Finset CV} {i j : ℕ} (hij : i ≠ j) :
    (S.filter fun x => kd x = some i ∨ kd x = some j).card = cnt i S + cnt j S := by
  unfold cnt
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 fun x _ h1 h2 => hij (by rw [h1] at h2; exact Option.some.inj h2)

lemma kd_some {x : CV} {k : ℕ} (h : kd x = some k) : ∃ i, x = some (k, i) := by
  cases x with
  | none => simp [kd] at h
  | some p => simp only [kd, Option.map_some, Option.some.injEq] at h; exact ⟨p.2, by rw [← h]⟩

/-- Left's parameter `a` in the families. -/
lemma aP_fam {vq : Bool} {S : Finset CV} {a d nq t : ℕ} (h : Fam S a d nq t) :
    aP cC (adjC vq) S none = a + (if vq then 0 else nq) := by
  unfold aP
  rw [move_none h]
  rw [rho_indep]
  · rcases vq
    · simp only [true_and, Bool.false_eq_true, if_false]
      rw [card_filter_two (by norm_num : (0 : ℕ) ≠ 2), h.2.2.1, h.2.2.2.2.1]
    · simp only [Bool.true_eq_false, false_and, or_false, if_true, add_zero]
      exact h.2.2.1
  · intro y hy
    obtain ⟨-, hk⟩ := Finset.mem_filter.1 hy
    rcases hk with hk | ⟨-, hk⟩ <;> obtain ⟨i, rfl⟩ := kd_some hk <;> rfl
  · intro x hx y hy
    obtain ⟨-, hkx⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hky⟩ := Finset.mem_filter.1 hy
    rcases hkx with hkx | ⟨-, hkx⟩ <;> obtain ⟨i, rfl⟩ := kd_some hkx
    · exact noOut (by norm_num) _
    · rcases hky with hky | ⟨-, hky⟩ <;> obtain ⟨i', rfl⟩ := kd_some hky <;>
        simp [adjC, adjB]

/-- What `q` leaves: kinds `0` and `1`. -/
lemma move_q {vq : Bool} {S : Finset CV} {a d t : ℕ} (h : Fam S a d 1 t) {p : ℕ × ℕ}
    (hq : some p ∈ S) (hp : p.1 = 2) :
    move (adjC vq) S (some p) = S.filter fun x => kd x = some 0 ∨ kd x = some 1 := by
  ext w
  simp only [move, Finset.mem_filter]
  cases w with
  | none => simp [adjC, adjB, hp, kd]
  | some p' =>
    by_cases hS : some p' ∈ S
    · have h3 := h.2.1 p' hS
      simp only [hS, true_and, kd, Option.map_some, Option.some.injEq]
      by_cases h2 : p'.1 = 2
      · have heq : some p' = some p := by
          have hc : cnt 2 S ≤ 1 := by rw [h.2.2.2.2.1]
          exact Finset.card_le_one.1 hc _ (Finset.mem_filter.2 ⟨hS, by simp [kd, h2]⟩) _
            (Finset.mem_filter.2 ⟨hq, by simp [kd, hp]⟩)
        simp [heq, h2]
      · have hne : some p' ≠ some p := by
          intro he; simp only [Option.some.injEq] at he; subst he; exact h2 hp
        simp only [ne_eq, hne, not_false_eq_true, true_and, adjC, adjB, hp, beq_self_eq_true,
          Bool.true_and, beq_iff_eq]
        omega
    · simp only [hS, false_and]

/-- What `q` leaves has value `-(a + d)`. -/
lemma q_option {vq : Bool} {S : Finset CV} {a d t : ℕ} (h : Fam S a d 1 t) {p : ℕ × ℕ}
    (hq : some p ∈ S) (hp : p.1 = 2) :
    SGame.Equiv (game cC (adjC vq) (move (adjC vq) S (some p))) (negInt (a + d)) := by
  have hred : ∀ y ∈ move (adjC vq) S (some p), cC y = false := by
    intro y hy
    rw [move_q h hq hp] at hy
    obtain ⟨-, hk⟩ := Finset.mem_filter.1 hy
    rcases hk with hk | hk <;> obtain ⟨i, rfl⟩ := kd_some hk <;> rfl
  have e := red_only_equiv (adj := adjC vq) _ hred
  have hind : ∀ x ∈ move (adjC vq) S (some p), ∀ y ∈ move (adjC vq) S (some p),
      ¬ adjC vq x y := by
    intro x hx y _
    rw [move_q h hq hp] at hx
    obtain ⟨-, hk⟩ := Finset.mem_filter.1 hx
    rcases hk with hk | hk <;> obtain ⟨i, rfl⟩ := kd_some hk <;> exact noOut (by norm_num) _
  have hr : rho cC (adjC vq) (move (adjC vq) S (some p)) = a + d := by
    rw [rho_indep _ hred hind, move_q h hq hp, card_filter_two (by norm_num), h.2.2.1, h.2.2.2.1]
  rw [hr] at e; exact e

lemma exists_kind {S : Finset CV} {k : ℕ} (h : 1 ≤ cnt k S) : ∃ i, some (k, i) ∈ S := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h
  obtain ⟨hxS, hk⟩ := Finset.mem_filter.1 hx
  obtain ⟨i, rfl⟩ := kd_some hk
  exact ⟨i, hxS⟩

lemma right_fam {vq : Bool} {S : Finset CV} {a d nq t : ℕ} (h : Fam S a d nq t) {g : SGame}
    (hg : g ∈ (game cC (adjC vq) S).right) :
    ∃ p : ℕ × ℕ, some p ∈ S ∧ p.1 ≤ 3 ∧ g = game cC (adjC vq) (move (adjC vq) S (some p)) := by
  obtain ⟨r, hr, hc, rfl⟩ := (mem_right_game cC (adjC vq)).1 hg
  cases r with
  | none => simp [cC] at hc
  | some p => exact ⟨p, hr, h.2.1 p hr, rfl⟩

lemma mem_right_fam {vq : Bool} {S : Finset CV} {p : ℕ × ℕ} (hp : some p ∈ S) :
    game cC (adjC vq) (move (adjC vq) S (some p)) ∈ (game cC (adjC vq) S).right :=
  (mem_right_game cC (adjC vq)).2 ⟨some p, hp, rfl, rfl⟩

/-! ### Evaluating `simplest` -/

lemma simplest_int_step (a : ℕ) :
    simplest (a + 1) (some (int (1 - (a : ℤ)))) = int (1 - ((a + 1 : ℕ) : ℤ)) := by
  simp only [simplest]
  split_ifs <;> first | (simp only [int.injEq]; omega) | (exfalso; omega)

lemma simplest_int_half (a : ℕ) : simplest a (some (int (1 - (a : ℤ)))) = half a 0 := by
  simp only [simplest]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma simplest_negInt_half (a : ℕ) :
    simplest (a + 1) (some (int (-(a : ℤ)))) = half (a + 1) 0 := by
  simp only [simplest]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma simplest_half_succ (a i : ℕ) : simplest a (some (half a i)) = half a (i + 1) := by
  simp [simplest]

/-! ### The three families -/

/-- `-a + 2^{-d}`: `int (1 - a)` when `d = 0`, `half a (d - 1)` otherwise. -/
def f1 (a : ℕ) : ℕ → DNum
  | 0 => int (1 - (a : ℤ))
  | d + 1 => half a d

lemma val_f1_gt (a d : ℕ) : -(a : ℚ) < val (f1 a d) := by
  cases d with
  | zero => simp [f1]
  | succ d => exact val_half_gt a d

lemma val_f1_le (a d : ℕ) : val (f1 a d) ≤ -(a : ℚ) + 1 := by
  cases d with
  | zero => simp [f1]
  | succ d => exact le_of_lt (val_half_lt a d)

/-- **Construction of `2^{-j}`, `1`, `0` and `-m`**: `v` with `a` isolated reds and `d` reds it
points to has value `-a + 2^{-d}`. -/
theorem fam_num (vq : Bool) : ∀ (n a d : ℕ) (S : Finset CV), a + d = n → Fam S a d 0 0 →
    SGame.Equiv (game cC (adjC vq) S) (DNum.game (f1 a d)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a d S hn h
  obtain ⟨hL, hLne⟩ := h.oneBlue.left_options (adj := adjC vq)
  rw [aP_fam h] at hL
  simp only [ite_self, add_zero] at hL
  have hopt : ∀ g ∈ (game cC (adjC vq) S).right,
      (1 ≤ a ∧ SGame.Equiv g (DNum.game (f1 (a - 1) d))) ∨
      (1 ≤ d ∧ SGame.Equiv g (DNum.game (f1 a (d - 1)))) := by
    intro g hg
    obtain ⟨p, hp, hp3, rfl⟩ := right_fam h hg
    have hpos := cnt_pos hp
    have hk : p.1 = 0 ∨ p.1 = 1 := by
      rcases (show p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 by omega) with h0 | h0 | h0 | h0
      · exact Or.inl h0
      · exact Or.inr h0
      · rw [h0, h.2.2.2.2.1] at hpos; omega
      · rw [h0, h.2.2.2.2.2] at hpos; omega
    have hfe := h.erase hp
    rw [move_eq_erase (noOut (by omega))]
    rcases hk with h0 | h0
    · rw [h0, h.2.2.1] at hpos
      simp only [h0, ite_true, show ¬ (0 : ℕ) = 1 by norm_num, show ¬ (0 : ℕ) = 2 by norm_num,
        show ¬ (0 : ℕ) = 3 by norm_num, ite_false] at hfe
      exact Or.inl ⟨hpos, ih (a - 1 + d) (by omega) _ _ _ rfl hfe⟩
    · rw [h0, h.2.2.2.1] at hpos
      simp only [h0, ite_true, show ¬ (1 : ℕ) = 0 by norm_num, show ¬ (1 : ℕ) = 2 by norm_num,
        show ¬ (1 : ℕ) = 3 by norm_num, ite_false] at hfe
      exact Or.inr ⟨hpos, ih (a + (d - 1)) (by omega) _ _ _ rfl hfe⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · -- no reds: `{0 | } = 1`
      have hRnil : (game cC (adjC vq) S).right = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro g hg; rcases hopt g hg with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      have e := number_core (W := none) hL hLne (by rintro w ⟨⟩)
        (by intro g hg; rw [hRnil] at hg; simp at hg)
      simpa [simplest, f1] using e
    · -- `a` isolated reds: `{-a | 2 - a} = 1 - a`
      obtain ⟨i, hi⟩ := exists_kind (show 1 ≤ cnt 0 S by rw [h.2.2.1]; exact ha)
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have e := number_core (W := some (f1 a' 0)) hL hLne
        (by
          rintro w ⟨⟩
          refine ⟨by have := val_f1_gt a' 0; simp only [f1, val_int] at this ⊢; push_cast; linarith,
            _, mem_right_fam hi, ?_⟩
          rcases hopt _ (mem_right_fam hi) with ⟨-, e⟩ | ⟨h1, -⟩
          · simpa using e
          · omega)
        (by
          intro g hg
          refine ⟨_, rfl, Or.inl ?_⟩
          rcases hopt g hg with ⟨-, e⟩ | ⟨h1, -⟩
          · exact ⟨_, by simpa using e, le_refl _⟩
          · omega)
      simp only [f1] at e ⊢
      rwa [simplest_int_step] at e
  · -- `d ≥ 1`: the least Right option is `-a + 2^{-(d-1)}`
    obtain ⟨i, hi⟩ := exists_kind (show 1 ≤ cnt 1 S by rw [h.2.2.2.1]; exact hd)
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have e := number_core (W := some (f1 a d')) hL hLne
      (by
        rintro w ⟨⟩
        refine ⟨val_f1_gt a d', _, mem_right_fam hi, ?_⟩
        rcases hopt _ (mem_right_fam hi) with ⟨-, e⟩ | ⟨-, e⟩
        · -- impossible: a kind-1 red gives the second case; both values agree anyway
          have hfe := h.erase hi
          rw [move_eq_erase (noOut (by norm_num))] at e
          simp only [ite_true, show ¬ (1 : ℕ) = 0 by norm_num, show ¬ (1 : ℕ) = 2 by norm_num,
            show ¬ (1 : ℕ) = 3 by norm_num, ite_false] at hfe
          have e2 := ih (a + d') (by omega) _ _ _ rfl hfe
          rw [move_eq_erase (noOut (by norm_num))]
          simpa using e2
        · simpa using e)
      (by
        intro g hg
        refine ⟨_, rfl, Or.inl ?_⟩
        rcases hopt g hg with ⟨h1, e⟩ | ⟨-, e⟩
        · refine ⟨_, e, ?_⟩
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          have h1 := val_f1_le (a' + 1) d'
          have h2 := val_half_gt a' d'
          show val (f1 (a' + 1) d') ≤ val (half a' d')
          push_cast at h1
          linarith
        · exact ⟨_, by simpa using e, le_refl _⟩)
    cases d' with
    | zero => simp only [f1] at e ⊢; rwa [simplest_int_half] at e
    | succ d' => simp only [f1] at e ⊢; rwa [simplest_half_succ] at e

/-- Right's moves in the two families with `q`. -/
lemma right_fam_q {vq : Bool} {S : Finset CV} {a d t : ℕ} (h : Fam S a d 1 t) {g : SGame}
    (hg : g ∈ (game cC (adjC vq) S).right) :
    (∃ i, some (0, i) ∈ S ∧ 1 ≤ a ∧ g = game cC (adjC vq) (S.erase (some (0, i))) ∧
      Fam (S.erase (some (0, i))) (a - 1) d 1 t) ∨
    (∃ i, some (1, i) ∈ S ∧ 1 ≤ d ∧ g = game cC (adjC vq) (S.erase (some (1, i))) ∧
      Fam (S.erase (some (1, i))) a (d - 1) 1 t) ∨
    SGame.Equiv g (negInt (a + d)) ∨
    (∃ i, some (3, i) ∈ S ∧ 1 ≤ t ∧ g = game cC (adjC vq) (S.erase (some (3, i))) ∧
      Fam (S.erase (some (3, i))) a d 1 (t - 1)) := by
  obtain ⟨⟨k, i⟩, hp, hp3, rfl⟩ := right_fam h hg
  have hpos := cnt_pos hp
  have hfe := h.erase hp
  simp only at hp3 hpos hfe
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [h.2.2.1] at hpos
    left
    refine ⟨i, hp, hpos, by rw [move_eq_erase (noOut (by norm_num))], by simpa using hfe⟩
  · rw [h.2.2.2.1] at hpos
    right; left
    refine ⟨i, hp, hpos, by rw [move_eq_erase (noOut (by norm_num))], by simpa using hfe⟩
  · right; right; left
    exact q_option h hp rfl
  · rw [h.2.2.2.2.2] at hpos
    right; right; right
    refine ⟨i, hp, hpos, by rw [move_eq_erase (noOut (by norm_num))], by simpa using hfe⟩

/-- **Construction of `-m + 2^{-j}`**: `a0` isolated reds and a red `q → v` (so `m = a0 + 1`),
with `t` reds `u`, `q → u`, `v → u` (so `j = t + 1`): value `-(a0 + 1) + 2^{-(t+1)}`. -/
theorem fam_half : ∀ (n a0 t : ℕ) (S : Finset CV), a0 + t = n → Fam S a0 0 1 t →
    SGame.Equiv (game cC (adjC false) S) (DNum.game (half (a0 + 1) t)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a0 t S hn h
  obtain ⟨hL, hLne⟩ := h.oneBlue.left_options (adj := adjC false)
  rw [aP_fam h] at hL
  simp only [Bool.false_eq_true, if_false] at hL
  have hopt : ∀ g ∈ (game cC (adjC false) S).right,
      (1 ≤ a0 ∧ SGame.Equiv g (DNum.game (half a0 t))) ∨
      SGame.Equiv g (DNum.game (int (-(a0 : ℤ)))) ∨
      (1 ≤ t ∧ SGame.Equiv g (DNum.game (half (a0 + 1) (t - 1)))) := by
    intro g hg
    rcases right_fam_q h hg with ⟨i, -, hpos, rfl, hfe⟩ | ⟨i, -, hpos, -, -⟩ | e |
        ⟨i, -, hpos, rfl, hfe⟩
    · left
      have := ih (a0 - 1 + t) (by omega) _ _ _ rfl hfe
      rw [show a0 - 1 + 1 = a0 by omega] at this
      exact ⟨hpos, this⟩
    · omega
    · right; left; rw [← negInt_eq_game]; simpa using e
    · right; right
      exact ⟨hpos, ih (a0 + (t - 1)) (by omega) _ _ _ rfl hfe⟩
  obtain ⟨iq, hq⟩ := exists_kind (show 1 ≤ cnt 2 S by rw [h.2.2.2.2.1])
  have hqopt : SGame.Equiv (game cC (adjC false) (move (adjC false) S (some (2, iq))))
      (DNum.game (int (-(a0 : ℤ)))) := by
    rw [← negInt_eq_game]; simpa using q_option (vq := false) h hq rfl
  cases t with
  | zero =>
    have e := number_core (W := some (int (-(a0 : ℤ)))) hL hLne
      (by
        rintro w ⟨⟩
        refine ⟨by simp only [val_int]; push_cast; linarith, _, mem_right_fam hq, hqopt⟩)
      (by
        intro g hg
        refine ⟨_, rfl, Or.inl ?_⟩
        rcases hopt g hg with ⟨-, e⟩ | e | ⟨h1, -⟩
        · refine ⟨_, e, ?_⟩
          have := val_half_gt a0 0; simp only [val_int]; push_cast; linarith
        · exact ⟨_, e, le_refl _⟩
        · omega)
    push_cast at e
    rwa [simplest_negInt_half] at e
  | succ t =>
    obtain ⟨iu, hu⟩ := exists_kind (show 1 ≤ cnt 3 S by rw [h.2.2.2.2.2]; omega)
    have huopt : SGame.Equiv (game cC (adjC false) (move (adjC false) S (some (3, iu))))
        (DNum.game (half (a0 + 1) t)) := by
      rcases hopt _ (mem_right_fam hu) with ⟨-, -⟩ | - | ⟨-, e⟩
      all_goals first
        | simpa using e
        | (have hfe := h.erase hu
           rw [move_eq_erase (noOut (by norm_num))]
           simp only [show ¬ (3 : ℕ) = 0 by norm_num, show ¬ (3 : ℕ) = 1 by norm_num,
             show ¬ (3 : ℕ) = 2 by norm_num, ite_true, ite_false] at hfe
           simpa using ih (a0 + t) (by omega) _ _ _ rfl hfe)
    have hlt := val_half_lt (a0 + 1) t
    push_cast at hlt
    have e := number_core (W := some (half (a0 + 1) t)) hL hLne
      (by
        rintro w ⟨⟩
        refine ⟨val_half_gt (a0 + 1) t, _,
          mem_right_fam hu, huopt⟩)
      (by
        intro g hg
        refine ⟨_, rfl, Or.inl ?_⟩
        rcases hopt g hg with ⟨-, e⟩ | e | ⟨-, e⟩
        · refine ⟨_, e, ?_⟩
          have := val_half_gt a0 (t + 1); linarith
        · refine ⟨_, e, ?_⟩; simp only [val_int]; push_cast; linarith
        · exact ⟨_, by simpa using e, le_refl _⟩)
    rwa [simplest_half_succ] at e

/-- **Construction of `T(a, b, t + 1)`**: `a` isolated reds, `d = b - a` reds `v` points to, a red
`q ↔ v`, and `t` reds `u` with `q → u`, `v → u`. -/
theorem fam_sw : ∀ (n a d t : ℕ) (S : Finset CV), a + d + t = n → Fam S a d 1 t →
    SGame.Equiv (game cC (adjC true) S) (Tsw a (a + d) t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a d t S hn h
  obtain ⟨hL, hLne⟩ := h.oneBlue.left_options (adj := adjC true)
  rw [aP_fam h] at hL
  simp only [ite_true, add_zero] at hL
  obtain ⟨iq, hq⟩ := exists_kind (show 1 ≤ cnt 2 S by rw [h.2.2.2.2.1])
  have hb : ∃ g ∈ (game cC (adjC true) S).right, SGame.Equiv g (negInt (a + d)) :=
    ⟨_, mem_right_fam hq, q_option h hq rfl⟩
  have hR : ∀ T : Option ℕ, (∀ t', t = t' + 1 → T = some t') →
      ∀ g ∈ (game cC (adjC true) S).right,
      (∃ y, SGame.Equiv g (DNum.game y) ∧ -((a + d : ℕ) : ℚ) ≤ val y) ∨
      (∃ a' b' t', SGame.Equiv g (Tsw a' b' t') ∧
        ((a' < a ∧ a' ≤ a + d) ∨ (a' = a ∧ a ≤ b' ∧ b' < a + d) ∨
         (a' = a ∧ b' = a + d ∧ ∃ t0, T = some t0 ∧ t' ≤ t0))) := by
    intro T hT g hg
    rcases right_fam_q h hg with ⟨i, -, hpos, rfl, hfe⟩ | ⟨i, -, hpos, rfl, hfe⟩ | e |
        ⟨i, -, hpos, rfl, hfe⟩
    · right
      refine ⟨a - 1, a - 1 + d, t, ih (a - 1 + d + t) (by omega) _ _ _ _ rfl hfe,
        Or.inl ⟨by omega, by omega⟩⟩
    · right
      refine ⟨a, a + (d - 1), t, ih (a + (d - 1) + t) (by omega) _ _ _ _ rfl hfe,
        Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    · left
      refine ⟨int (-((a + d : ℕ) : ℤ)), by rw [← negInt_eq_game]; exact e, by simp⟩
    · right
      refine ⟨a, a + d, t - 1, ih (a + d + (t - 1)) (by omega) _ _ _ _ rfl hfe,
        Or.inr (Or.inr ⟨rfl, rfl, t - 1, hT (t - 1) (by omega), le_refl _⟩)⟩
  cases t with
  | zero =>
    have e := switch_core (T := none) (Nat.le_add_right a d) hL hLne hb (by rintro t ⟨⟩)
      (hR none (fun t' ht' => by omega))
    simpa [tIdx] using e
  | succ t =>
    obtain ⟨iu, hu⟩ := exists_kind (show 1 ≤ cnt 3 S by rw [h.2.2.2.2.2]; omega)
    have hfe := h.erase hu
    simp only [show ¬ (3 : ℕ) = 0 by norm_num, show ¬ (3 : ℕ) = 1 by norm_num,
      show ¬ (3 : ℕ) = 2 by norm_num, ite_true, ite_false, Nat.add_sub_cancel] at hfe
    have hT : ∀ t', some t = some t' → ∃ g ∈ (game cC (adjC true) S).right,
        SGame.Equiv g (Tsw a (a + d) t') := by
      rintro t' ⟨⟩
      refine ⟨_, mem_right_fam hu, ?_⟩
      rw [move_eq_erase (noOut (by norm_num))]
      exact ih (a + d + t) (by omega) _ _ _ _ rfl hfe
    have e := switch_core (T := some t) (Nat.le_add_right a d) hL hLne hb hT
      (hR (some t) (fun t' ht' => by rw [show t' = t by omega]))
    simpa [tIdx] using e

end DigraphPlacement
