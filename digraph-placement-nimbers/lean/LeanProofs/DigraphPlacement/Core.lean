import Mathlib

/-!
# Digraph placement: a minimal core of short partisan games

Mathlib (v4.34) no longer contains combinatorial game theory, so this file builds the small part of
the standard theory (Siegel, *Combinatorial Game Theory*, GSM 146, Ch. II) that the two Digraph
placement papers use:

* `SGame`: short games, a left and a right list of options.
* `SGame.le`: Conway's order, `G ≤ H` iff no `G^L` has `H ≤ G^L` and no `H^R` has `H^R ≤ G`
  (Siegel, Theorem II.1.20 characterises `G ≥ H` via outcomes of `G - H` in this way; we take the
  recursive form as the definition). `le_refl`, `le_trans`; `Equiv` is `≤` both ways.
* `nim n`, with `nim_incomp`: distinct nimbers are incomparable.
* `neg`, with `neg_le_neg_iff` and `neg_nim`.
* `congr_equiv`: games whose options match up to `≈` are equal.
* Digraph placement positions on a vertex set `S : Finset V` with colouring `c : V → Bool`
  (`true` = blue = Left) and arcs `adj`; `move S v` deletes the closed out-neighbourhood of `v`;
  `game c adj S` is the position as a game; colour reversal is negation (`game_not`).
-/

namespace DigraphPlacement

/-- Short games: finitely many left and right options. -/
inductive SGame
  | mk : List SGame → List SGame → SGame

namespace SGame

def left : SGame → List SGame
  | mk l _ => l

def right : SGame → List SGame
  | mk _ r => r

@[simp] lemma left_mk (l r : List SGame) : (mk l r).left = l := rfl
@[simp] lemma right_mk (l r : List SGame) : (mk l r).right = r := rfl

lemma sizeOf_left_lt {x a : SGame} (h : a ∈ x.left) : sizeOf a < sizeOf x := by
  cases x with
  | mk l r =>
    rw [left_mk] at h
    have := List.sizeOf_lt_of_mem h
    simp only [mk.sizeOf_spec]
    omega

lemma sizeOf_right_lt {x a : SGame} (h : a ∈ x.right) : sizeOf a < sizeOf x := by
  cases x with
  | mk l r =>
    rw [right_mk] at h
    have := List.sizeOf_lt_of_mem h
    simp only [mk.sizeOf_spec]
    omega

/-- Conway's order on short games. -/
def le (x y : SGame) : Prop :=
  (∀ a ∈ x.left, ¬ le y a) ∧ (∀ b ∈ y.right, ¬ le b x)
termination_by sizeOf x + sizeOf y
decreasing_by
  · have := sizeOf_left_lt ‹a ∈ x.left›; omega
  · have := sizeOf_right_lt ‹b ∈ y.right›; omega

lemma le_iff {x y : SGame} :
    le x y ↔ (∀ a ∈ x.left, ¬ le y a) ∧ (∀ b ∈ y.right, ¬ le b x) := by
  rw [le]

/-- `x ≈ y`: equal as games. -/
def Equiv (x y : SGame) : Prop := le x y ∧ le y x

theorem le_refl (x : SGame) : le x x := by
  rw [le_iff]
  constructor
  · intro a ha h
    rw [le_iff] at h
    exact h.1 a ha (le_refl a)
  · intro b hb h
    rw [le_iff] at h
    exact h.2 b hb (le_refl b)
termination_by sizeOf x
decreasing_by
  · exact sizeOf_left_lt ha
  · exact sizeOf_right_lt hb

/-- A left option is not `≥` its game: `¬ x ≤ x^L`. -/
lemma not_le_left {x a : SGame} (ha : a ∈ x.left) : ¬ le x a := fun h =>
  ((le_iff.1 (le_refl x)).1 a ha) h

/-- A right option is not `≤` its game: `¬ x^R ≤ x`. -/
lemma not_right_le {x b : SGame} (hb : b ∈ x.right) : ¬ le b x := fun h =>
  ((le_iff.1 (le_refl x)).2 b hb) h

theorem le_trans {x y z : SGame} (hxy : le x y) (hyz : le y z) : le x z := by
  rw [le_iff] at hxy hyz ⊢
  constructor
  · intro a ha hza
    exact hxy.1 a ha (le_trans (by rw [le_iff]; exact hyz) hza)
  · intro b hb hbx
    exact hyz.2 b hb (le_trans hbx (by rw [le_iff]; exact hxy))
termination_by sizeOf x + sizeOf y + sizeOf z
decreasing_by
  · have := sizeOf_left_lt ha; omega
  · have := sizeOf_right_lt hb; omega

lemma Equiv.refl (x : SGame) : Equiv x x := ⟨le_refl x, le_refl x⟩
lemma Equiv.symm {x y : SGame} (h : Equiv x y) : Equiv y x := ⟨h.2, h.1⟩
lemma Equiv.trans {x y z : SGame} (h1 : Equiv x y) (h2 : Equiv y z) : Equiv x z :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-- **Congruence.** If every left option of each game is `≈` some left option of the other, and
likewise on the right, the games are equal. -/
theorem congr_equiv {x y : SGame}
    (hl1 : ∀ a ∈ x.left, ∃ a' ∈ y.left, Equiv a a')
    (hl2 : ∀ a' ∈ y.left, ∃ a ∈ x.left, Equiv a a')
    (hr1 : ∀ b ∈ x.right, ∃ b' ∈ y.right, Equiv b b')
    (hr2 : ∀ b' ∈ y.right, ∃ b ∈ x.right, Equiv b b') : Equiv x y := by
  constructor
  · rw [le_iff]
    constructor
    · intro a ha hya
      obtain ⟨a', ha', he⟩ := hl1 a ha
      exact not_le_left ha' (le_trans hya he.1)
    · intro b' hb' hbx
      obtain ⟨b, hb, he⟩ := hr2 b' hb'
      exact not_right_le hb (le_trans he.1 hbx)
  · rw [le_iff]
    constructor
    · intro a' ha' hxa
      obtain ⟨a, ha, he⟩ := hl2 a' ha'
      exact not_le_left ha (le_trans hxa he.2)
    · intro b hb hby
      obtain ⟨b', hb', he⟩ := hr1 b hb
      exact not_right_le hb' (le_trans he.2 hby)

/-! ### Negation -/

def neg : SGame → SGame
  | mk l r => mk (r.attach.map fun b => neg b.1) (l.attach.map fun a => neg a.1)
termination_by x => sizeOf x
decreasing_by
  · have := List.sizeOf_lt_of_mem b.2; simp only [mk.sizeOf_spec]; omega
  · have := List.sizeOf_lt_of_mem a.2; simp only [mk.sizeOf_spec]; omega

lemma mem_left_neg {x a : SGame} : a ∈ (neg x).left ↔ ∃ b ∈ x.right, a = neg b := by
  cases x with
  | mk l r =>
    rw [neg]
    simp only [left_mk, right_mk, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

lemma mem_right_neg {x a : SGame} : a ∈ (neg x).right ↔ ∃ b ∈ x.left, a = neg b := by
  cases x with
  | mk l r =>
    rw [neg]
    simp only [left_mk, right_mk, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

theorem neg_le_neg_iff {x y : SGame} : le (neg x) (neg y) ↔ le y x := by
  rw [le_iff, le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro a ha hxa
      exact h2 (neg a) (mem_right_neg.2 ⟨a, ha, rfl⟩) ((neg_le_neg_iff).2 hxa)
    · intro b hb hby
      exact h1 (neg b) (mem_left_neg.2 ⟨b, hb, rfl⟩) ((neg_le_neg_iff).2 hby)
  · rintro ⟨h1, h2⟩
    constructor
    · intro a ha hya
      obtain ⟨b, hb, rfl⟩ := mem_left_neg.1 ha
      exact h2 b hb ((neg_le_neg_iff).1 hya)
    · intro b hb hbx
      obtain ⟨a, ha, rfl⟩ := mem_right_neg.1 hb
      exact h1 a ha ((neg_le_neg_iff).1 hbx)
termination_by sizeOf x + sizeOf y
decreasing_by
  all_goals first
    | (have := sizeOf_left_lt ‹_ ∈ SGame.left _›; omega)
    | (have := sizeOf_right_lt ‹_ ∈ SGame.right _›; omega)

lemma Equiv.neg {x y : SGame} (h : Equiv x y) : Equiv (neg x) (neg y) :=
  ⟨neg_le_neg_iff.2 h.2, neg_le_neg_iff.2 h.1⟩

/-! ### Nimbers -/

/-- `nimList n = [*0, ..., *(n-1)]`. -/
def nimList : ℕ → List SGame
  | 0 => []
  | n + 1 => nimList n ++ [mk (nimList n) (nimList n)]

/-- The nimber `*n = {*0, ..., *(n-1) | *0, ..., *(n-1)}`. -/
def nim (n : ℕ) : SGame := mk (nimList n) (nimList n)

lemma mem_nimList {n : ℕ} {a : SGame} : a ∈ nimList n ↔ ∃ i < n, a = nim i := by
  induction n with
  | zero => simp [nimList]
  | succ n ih =>
    simp only [nimList, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl

lemma mem_left_nim {n : ℕ} {a : SGame} : a ∈ (nim n).left ↔ ∃ i < n, a = nim i := mem_nimList
lemma mem_right_nim {n : ℕ} {a : SGame} : a ∈ (nim n).right ↔ ∃ i < n, a = nim i := mem_nimList

/-- Distinct nimbers are incomparable. -/
theorem nim_incomp {i k : ℕ} (h : i ≠ k) : ¬ le (nim i) (nim k) := by
  intro hle
  rcases Nat.lt_or_gt_of_ne h with hik | hki
  · exact not_right_le (mem_right_nim.2 ⟨i, hik, rfl⟩) hle
  · exact not_le_left (mem_left_nim.2 ⟨k, hki, rfl⟩) hle

lemma nim_le_nim_iff {i k : ℕ} : le (nim i) (nim k) ↔ i = k := by
  constructor
  · intro h; by_contra hne; exact nim_incomp hne h
  · rintro rfl; exact le_refl _

/-- `-*n ≈ *n` (in fact the two are equal as trees). -/
theorem neg_nim (n : ℕ) : Equiv (neg (nim n)) (nim n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    apply congr_equiv
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_left_neg.1 ha
      obtain ⟨i, hi, rfl⟩ := mem_right_nim.1 hb
      exact ⟨nim i, mem_left_nim.2 ⟨i, hi, rfl⟩, ih i hi⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_left_nim.1 ha
      exact ⟨neg (nim i), mem_left_neg.2 ⟨nim i, mem_right_nim.2 ⟨i, hi, rfl⟩, rfl⟩, ih i hi⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_right_neg.1 ha
      obtain ⟨i, hi, rfl⟩ := mem_left_nim.1 hb
      exact ⟨nim i, mem_right_nim.2 ⟨i, hi, rfl⟩, ih i hi⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_right_nim.1 ha
      exact ⟨neg (nim i), mem_right_neg.2 ⟨nim i, mem_left_nim.2 ⟨i, hi, rfl⟩, rfl⟩, ih i hi⟩

end SGame

/-! ### Digraph placement positions -/

open SGame

variable {V : Type*} [DecidableEq V] (c : V → Bool) (adj : V → V → Prop) [DecidableRel adj]

/-- Playing `v` deletes `v` and its out-neighbours. -/
def move (S : Finset V) (v : V) : Finset V := S.filter fun w => w ≠ v ∧ ¬ adj v w

variable {adj} in
lemma move_subset (S : Finset V) (v : V) : move adj S v ⊆ S := Finset.filter_subset _ _

variable {adj} in
lemma card_move_lt {S : Finset V} {v : V} (hv : v ∈ S) : (move adj S v).card < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, hv, by simp⟩)

variable {adj} in
lemma move_mono {S T : Finset V} (h : T ⊆ S) (v : V) : move adj T v ⊆ move adj S v :=
  Finset.filter_subset_filter _ h

/-- The game with fuel `n` (enough fuel: `S.card ≤ n`). -/
noncomputable def gameAux : ℕ → Finset V → SGame
  | 0, _ => mk [] []
  | n + 1, S => mk ((S.toList.filter fun v => c v).map fun v => gameAux n (move adj S v))
      ((S.toList.filter fun v => !c v).map fun v => gameAux n (move adj S v))

lemma gameAux_fuel : ∀ (n n' : ℕ) (S : Finset V), S.card ≤ n → S.card ≤ n' →
    gameAux c adj n S = gameAux c adj n' S := by
  intro n
  induction n with
  | zero =>
    intro n' S h _
    have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
    subst hS
    cases n' <;> simp [gameAux]
  | succ n ih =>
    intro n' S h h'
    cases n' with
    | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h')
      subst hS
      simp [gameAux]
    | succ n' =>
      simp only [gameAux, mk.injEq]
      constructor <;>
      · apply List.map_congr_left
        intro v hv
        have hvS : v ∈ S := Finset.mem_toList.1 (List.mem_of_mem_filter hv)
        have := card_move_lt (adj := adj) hvS
        exact ih n' _ (by omega) (by omega)

/-- A Digraph placement position on vertex set `S`, as a game. -/
noncomputable def game (S : Finset V) : SGame := gameAux c adj S.card S

lemma mem_left_game {S : Finset V} {a : SGame} :
    a ∈ (game c adj S).left ↔ ∃ v ∈ S, c v = true ∧ a = game c adj (move adj S v) := by
  rcases h : S.card with _ | n
  · have hS : S = ∅ := Finset.card_eq_zero.1 h
    subst hS
    simp [game, gameAux]
  · rw [game, h, gameAux]
    simp only [left_mk, List.mem_map, List.mem_filter, Finset.mem_toList]
    constructor
    · rintro ⟨v, ⟨hv, hc⟩, rfl⟩
      refine ⟨v, hv, hc, ?_⟩
      have := card_move_lt (adj := adj) hv
      exact gameAux_fuel c adj _ _ _ (by omega) le_rfl
    · rintro ⟨v, hv, hc, rfl⟩
      refine ⟨v, ⟨hv, hc⟩, ?_⟩
      have := card_move_lt (adj := adj) hv
      exact gameAux_fuel c adj _ _ _ (by omega) le_rfl

lemma mem_right_game {S : Finset V} {a : SGame} :
    a ∈ (game c adj S).right ↔ ∃ v ∈ S, c v = false ∧ a = game c adj (move adj S v) := by
  rcases h : S.card with _ | n
  · have hS : S = ∅ := Finset.card_eq_zero.1 h
    subst hS
    simp [game, gameAux]
  · rw [game, h, gameAux]
    simp only [right_mk, List.mem_map, List.mem_filter, Finset.mem_toList, Bool.not_eq_true']
    constructor
    · rintro ⟨v, ⟨hv, hc⟩, rfl⟩
      refine ⟨v, hv, hc, ?_⟩
      have := card_move_lt (adj := adj) hv
      exact gameAux_fuel c adj _ _ _ (by omega) le_rfl
    · rintro ⟨v, hv, hc, rfl⟩
      refine ⟨v, ⟨hv, hc⟩, ?_⟩
      have := card_move_lt (adj := adj) hv
      exact gameAux_fuel c adj _ _ _ (by omega) le_rfl

/-- **Colour reversal is negation**: swapping the colours of a position gives `-G`. -/
theorem game_not (S : Finset V) : Equiv (game (fun v => !c v) adj S) (neg (game c adj S)) := by
  apply congr_equiv
  · intro a ha
    obtain ⟨v, hv, hc, rfl⟩ := (mem_left_game _ adj).1 ha
    have := card_move_lt (adj := adj) hv
    refine ⟨neg (game c adj (move adj S v)), mem_left_neg.2 ⟨_, (mem_right_game c adj).2
      ⟨v, hv, by simpa using hc, rfl⟩, rfl⟩, game_not (move adj S v)⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_left_neg.1 ha
    obtain ⟨v, hv, hc, rfl⟩ := (mem_right_game c adj).1 hb
    have := card_move_lt (adj := adj) hv
    exact ⟨_, (mem_left_game _ adj).2 ⟨v, hv, by simpa using hc, rfl⟩, game_not (move adj S v)⟩
  · intro a ha
    obtain ⟨v, hv, hc, rfl⟩ := (mem_right_game _ adj).1 ha
    have := card_move_lt (adj := adj) hv
    refine ⟨neg (game c adj (move adj S v)), mem_right_neg.2 ⟨_, (mem_left_game c adj).2
      ⟨v, hv, by simpa using hc, rfl⟩, rfl⟩, game_not (move adj S v)⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_right_neg.1 ha
    obtain ⟨v, hv, hc, rfl⟩ := (mem_left_game c adj).1 hb
    have := card_move_lt (adj := adj) hv
    exact ⟨_, (mem_right_game _ adj).2 ⟨v, hv, by simpa using hc, rfl⟩, game_not (move adj S v)⟩
termination_by S.card

/-! ### Runs: consecutive moves by one player -/

/-- `LRun S k`: Left can make `k` moves in a row in `S` (Right passing). -/
inductive LRun : Finset V → ℕ → Prop
  | zero (S : Finset V) : LRun S 0
  | step (S : Finset V) (v : V) (k : ℕ) : v ∈ S → c v = true → LRun (move adj S v) k →
      LRun S (k + 1)

variable {c adj}

/-- (M): deleting vertices never lengthens Left's runs. -/
lemma LRun.mono {T S : Finset V} {k : ℕ} (h : LRun c adj T k) (hTS : T ⊆ S) : LRun c adj S k := by
  induction h generalizing S with
  | zero => exact LRun.zero S
  | step T v k hv hc _ ih => exact LRun.step S v k (hTS hv) hc (ih (move_mono hTS v))

lemma LRun.le {S : Finset V} {k : ℕ} (h : LRun c adj S k) {k' : ℕ} (hk : k' ≤ k) :
    LRun c adj S k' := by
  induction h generalizing k' with
  | zero => rw [Nat.le_zero.1 hk]; exact LRun.zero _
  | step S v k hv hc _ ih =>
    rcases k' with _ | k'
    · exact LRun.zero _
    · exact LRun.step S v k' hv hc (ih (by omega))

/-- Each move of a run uses up its own blue vertex. -/
lemma LRun.le_card {S : Finset V} {k : ℕ} (h : LRun c adj S k) :
    k ≤ (S.filter fun v => c v = true).card := by
  induction h with
  | zero => exact Nat.zero_le _
  | step S v k hv hc _ ih =>
    have : ((move adj S v).filter fun v => c v = true).card <
        (S.filter fun v => c v = true).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset_filter _ (move_subset S v), ?_⟩
      intro heq
      have : v ∈ (move adj S v).filter fun v => c v = true := by
        rw [heq]; exact Finset.mem_filter.2 ⟨hv, hc⟩
      simp [move] at this
    omega

end DigraphPlacement
