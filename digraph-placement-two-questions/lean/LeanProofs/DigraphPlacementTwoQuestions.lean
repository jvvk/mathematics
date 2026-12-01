import LeanProofs.DigraphPlacement.Core

/-!
# Two questions on Digraph placement

Formalises parts of `digraph-placement-two-questions/paper/digraph.tex` (Jandhyala, preprint v1,
30 Nov 2026), on the short-game core of `LeanProofs/DigraphPlacement/Core.lean`.

**Section 3 (connected realisations): formalised in full**, with these conventions.
A position is a vertex set `S` with colouring and arcs; strongly / weakly connected means every
vertex of `S` reaches every other along arcs inside `S` (forwards / in either direction). The
orders `f_c(0)`, `f_sc(0)` are taken over nonempty positions (the empty digraph is `0`).

* `hub_equiv`, `hub_sconn` (Lemma 1, hub): adding a blue vertex joined both ways to every vertex of
  a nonempty position in which Left has a winning first move gives a strongly connected position
  equal to it.
* `sconn_realisation` (Theorem 2, first sentence for every position value): every position is
  equal to a strongly connected position, with at most one more vertex when its value is not `0`.
  (That *every* short game is a position value is Clow and McKay's universality theorem,
  arXiv:2407.12219, cited by the paper, not formalised.)
* `int_run`, `f_int`, `f_sc_int`, `f_sc_negInt` (integers): a position equal to `n ≥ 1` lets Left
  move `n` times in a row, so `f(n) = n`; for `|n| ≥ 2`, `f_sc(n) = n + 1`.
* `f_c_zero`, `f_sc_zero`: `f_c(0) = 3`, `f_sc(0) = 4`.

**Section 4 (one blue vertex): partial.** Formalised: Lemma 4 (1)-(3) (`T_incomp_a`, `T_incomp_b`,
`T_le_T_iff`, `negInt_lt_T`), Lemma 5 (`rev_le`), and the closing count
`(k+1) + 1 + (k-1) + C(k+1,2) + Σ_{b<k} (b+1)(k-b) = C(k+3,3) + k` (`count_identity`).
Not formalised: Lemma 4 (4) (canonical form), the bypass rule for reversible options, Theorem 3's
classification, its constructions and its least red counts (these need the canonical-form,
simplest-number and birthday theory, which this core does not contain).

**Simplification recorded.** For `f_sc(n) = n + 1` the paper orders all `n` vertices of an
`n`-vertex realisation into an acyclic run; the formal proof needs only the first vertex of the run,
which has no out-neighbour, so it reaches nothing and the digraph is not strongly connected.
-/

namespace DigraphPlacement

open SGame

/-! ### Zero, integers -/

/-- The game `0 = { | }`. -/
def zero : SGame := mk [] []

/-- `intG n = n = {n-1 | }`. -/
def intG : ℕ → SGame
  | 0 => zero
  | n + 1 => mk [intG n] []

/-- `negInt n = -n = { | -(n-1)}`. -/
def negInt : ℕ → SGame
  | 0 => zero
  | n + 1 => mk [] [negInt n]

lemma le_zero_of_left_nil {x : SGame} (h : x.left = []) : le x zero := by
  rw [le_iff]; simp [h, zero]

lemma zero_le_of_right_nil {x : SGame} (h : x.right = []) : le zero x := by
  rw [le_iff]; simp [h, zero]

lemma le_zero_iff {x : SGame} : le x zero ↔ ∀ a ∈ x.left, ¬ le zero a := by
  rw [le_iff]; simp [zero]

lemma zero_le_iff {x : SGame} : le zero x ↔ ∀ b ∈ x.right, ¬ le b zero := by
  rw [le_iff]; simp [zero]

@[simp] lemma left_negInt (n : ℕ) : (negInt n).left = [] := by cases n <;> rfl
@[simp] lemma right_intG (n : ℕ) : (intG n).right = [] := by cases n <;> rfl

lemma le_iff_of_left_nil {x y : SGame} (hx : x.left = []) :
    le x y ↔ ∀ b ∈ y.right, ¬ le b x := by
  rw [le_iff]; simp [hx]

lemma le_iff_of_right_nil {x y : SGame} (hy : y.right = []) :
    le x y ↔ ∀ a ∈ x.left, ¬ le y a := by
  rw [le_iff]; simp [hy]

/-- `-i ≤ -j ↔ j ≤ i`. -/
theorem negInt_le_negInt_iff : ∀ i j : ℕ, le (negInt i) (negInt j) ↔ j ≤ i
  | i, 0 => by rw [le_iff_of_left_nil (left_negInt i)]; simp [negInt, zero]
  | i, j + 1 => by
    rw [le_iff_of_left_nil (left_negInt i)]
    simp only [negInt, right_mk, List.mem_singleton, forall_eq, negInt_le_negInt_iff j i]
    omega
termination_by i j => i + j

/-- `i ≤ j ↔ i ≤ j` for the integer games. -/
theorem intG_le_intG_iff : ∀ i j : ℕ, le (intG i) (intG j) ↔ i ≤ j
  | 0, j => by rw [le_iff_of_right_nil (right_intG j)]; simp [intG, zero]
  | i + 1, j => by
    rw [le_iff_of_right_nil (right_intG j)]
    simp only [intG, left_mk, List.mem_singleton, forall_eq, intG_le_intG_iff j i]
    omega
termination_by i j => i + j

lemma neg_zero : neg zero = zero := by simp [zero, neg]

theorem neg_neg_equiv (x : SGame) : Equiv (neg (neg x)) x := by
  apply congr_equiv
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_left_neg.1 ha
    obtain ⟨a', ha', rfl⟩ := mem_right_neg.1 hb
    exact ⟨a', ha', neg_neg_equiv a'⟩
  · intro a ha
    exact ⟨neg (neg a), mem_left_neg.2 ⟨neg a, mem_right_neg.2 ⟨a, ha, rfl⟩, rfl⟩, neg_neg_equiv a⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_right_neg.1 hb
    obtain ⟨b', hb', rfl⟩ := mem_left_neg.1 ha
    exact ⟨b', hb', neg_neg_equiv b'⟩
  · intro b hb
    exact ⟨neg (neg b), mem_right_neg.2 ⟨neg b, mem_left_neg.2 ⟨b, hb, rfl⟩, rfl⟩, neg_neg_equiv b⟩
termination_by sizeOf x
decreasing_by
  all_goals first
    | exact sizeOf_left_lt ‹_ ∈ x.left›
    | exact sizeOf_right_lt ‹_ ∈ x.right›

/-! ### Positions: general facts -/

variable {V : Type} [DecidableEq V] {c : V → Bool} {adj : V → V → Prop} [DecidableRel adj]

lemma game_empty_left : (game c adj ∅).left = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro a ha
  obtain ⟨v, hv, -⟩ := (mem_left_game c adj).1 ha
  simp at hv

lemma game_empty_right : (game c adj ∅).right = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro a ha
  obtain ⟨v, hv, -⟩ := (mem_right_game c adj).1 ha
  simp at hv

lemma game_empty_equiv : Equiv (game c adj ∅) zero :=
  ⟨le_zero_of_left_nil game_empty_left, zero_le_of_right_nil game_empty_right⟩

/-- A position with no blue vertex is `≤ 0`. -/
lemma le_zero_of_no_blue {S : Finset V} (h : ∀ v ∈ S, c v = false) : le (game c adj S) zero := by
  apply le_zero_of_left_nil
  apply List.eq_nil_iff_forall_not_mem.2
  intro a ha
  obtain ⟨v, hv, hc, -⟩ := (mem_left_game c adj).1 ha
  simp [h v hv] at hc

/-- A position with no red vertex is `≥ 0`. -/
lemma zero_le_of_no_red {S : Finset V} (h : ∀ v ∈ S, c v = true) : le zero (game c adj S) := by
  apply zero_le_of_right_nil
  apply List.eq_nil_iff_forall_not_mem.2
  intro a ha
  obtain ⟨v, hv, hc, -⟩ := (mem_right_game c adj).1 ha
  simp [h v hv] at hc

/-- A blue move that clears the board wins for Left moving first: `G ≰ 0`. -/
lemma not_le_zero_of_blue_clear {S : Finset V} {v : V} (hv : v ∈ S) (hc : c v = true)
    (h : le zero (game c adj (move adj S v))) : ¬ le (game c adj S) zero := fun hle =>
  le_zero_iff.1 hle _ ((mem_left_game c adj).2 ⟨v, hv, hc, rfl⟩) h

lemma not_zero_le_of_red {S : Finset V} {r : V} (hr : r ∈ S) (hc : c r = false)
    (h : le (game c adj (move adj S r)) zero) : ¬ le zero (game c adj S) := fun hle =>
  zero_le_iff.1 hle _ ((mem_right_game c adj).2 ⟨r, hr, hc, rfl⟩) h

/-- A nonempty position equal to `0` has a vertex of each colour. -/
lemma zero_has_both {S : Finset V} (hS : S.Nonempty) (h : Equiv (game c adj S) zero) :
    (∃ v ∈ S, c v = true) ∧ (∃ v ∈ S, c v = false) := by
  obtain ⟨v, hv⟩ := hS
  constructor
  · by_contra hno
    push Not at hno
    have hno' : ∀ w ∈ S, c w = false := fun w hw => by simpa using hno w hw
    exact not_zero_le_of_red hv (hno' v hv)
      (le_zero_of_no_blue fun w hw => hno' w (move_subset S v hw)) h.2
  · by_contra hno
    push Not at hno
    have hno' : ∀ w ∈ S, c w = true := fun w hw => by simpa using hno w hw
    exact not_le_zero_of_blue_clear hv (hno' v hv)
      (zero_le_of_no_red fun w hw => hno' w (move_subset S v hw)) h.1

/-! ### Integers: tempo -/

/-- If `n ≤ P` then Left can make `n` moves in a row in `P` (Right playing only in `-n`). -/
theorem int_run : ∀ (k : ℕ) (S : Finset V), le (intG k) (game c adj S) → LRun c adj S k
  | 0, S, _ => LRun.zero S
  | k + 1, S, h => by
    rw [le_iff] at h
    have h1 : ¬ le (game c adj S) (intG k) := h.1 (intG k) (by simp [intG])
    rw [le_iff_of_right_nil (right_intG k)] at h1
    push Not at h1
    obtain ⟨a, ha, hka⟩ := h1
    obtain ⟨v, hv, hc, rfl⟩ := (mem_left_game c adj).1 ha
    exact LRun.step S v k hv hc (int_run k _ hka)

/-! ### Connectivity -/

/-- Strongly connected: every vertex of `S` reaches every vertex of `S` along arcs inside `S`. -/
def SConn {W : Type} (adj : W → W → Prop) (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) x y

/-- Weakly connected: the same, ignoring arc directions. -/
def WConn {W : Type} (adj : W → W → Prop) (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ (adj a b ∨ adj b a)) x y

lemma exists_step_into {W : Type} {R : W → W → Prop} {x y : W}
    (h : Relation.ReflTransGen R x y) (hxy : x ≠ y) : ∃ a, R a y ∧ a ≠ y := by
  induction h with
  | refl => exact absurd rfl hxy
  | tail hxb hby ih =>
    rename_i b y
    by_cases hb : b = y
    · subst hb; exact ih hxy
    · exact ⟨b, hby, hb⟩

/-- In a strongly connected digraph on at least two vertices, every vertex has an out-neighbour. -/
lemma SConn.exists_out {W : Type} {adj : W → W → Prop} {S : Finset W} (h : SConn adj S)
    {v w : W} (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) : ∃ x ∈ S, x ≠ v ∧ adj v x := by
  by_contra hno
  push Not at hno
  have : ∀ z, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) v z → z = v := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨-, hb, hadj⟩ := hst
      subst ih
      by_contra hne
      exact hno _ hb hne hadj
  exact hvw (this w (h v hv w hw)).symm

/-! ### The hub (Lemma 1) -/

/-- Hub colouring: the new vertex `none` is blue. -/
def hubCol (c : V → Bool) : Option V → Bool
  | none => true
  | some v => c v

/-- Hub arcs: `none` and every old vertex point at each other; old arcs are kept. -/
def hubAdj (adj : V → V → Prop) : Option V → Option V → Prop
  | some v, some w => adj v w
  | none, some _ => True
  | some _, none => True
  | none, none => False

instance : DecidableRel (hubAdj adj) := fun p q => by
  cases p <;> cases q <;> simp only [hubAdj] <;> infer_instance

/-- The hub position on `S`: `S` plus the new vertex. -/
def hubSet (S : Finset V) : Finset (Option V) := insert none (S.map Function.Embedding.some)

lemma card_hubSet (S : Finset V) : (hubSet S).card = S.card + 1 := by
  rw [hubSet, Finset.card_insert_of_notMem (by simp), Finset.card_map]

lemma move_map_some (T : Finset V) (v : V) :
    move (hubAdj adj) (T.map Function.Embedding.some) (some v) =
      (move adj T v).map Function.Embedding.some := by
  ext q
  rw [move, Finset.mem_filter]
  cases q <;> simp [hubAdj, move]

lemma move_hub_some (S : Finset V) (v : V) :
    move (hubAdj adj) (hubSet S) (some v) = (move adj S v).map Function.Embedding.some := by
  ext q
  rw [move, Finset.mem_filter]
  cases q <;> simp [hubAdj, hubSet, move]

lemma move_hub_none (S : Finset V) : move (hubAdj adj) (hubSet S) none = ∅ := by
  ext q
  rw [move, Finset.mem_filter]
  cases q <;> simp [hubAdj, hubSet, move]

/-- Old vertices alone play exactly as before. -/
theorem game_map_some (T : Finset V) :
    Equiv (game (hubCol c) (hubAdj adj) (T.map Function.Embedding.some)) (game c adj T) := by
  apply congr_equiv
  · intro a ha
    obtain ⟨q, hq, hc, rfl⟩ := (mem_left_game _ _).1 ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hq
    simp only [Function.Embedding.some_apply] at hc ⊢
    have := card_move_lt (adj := adj) hv
    refine ⟨_, (mem_left_game c adj).2 ⟨v, hv, hc, rfl⟩, ?_⟩
    rw [move_map_some]
    exact game_map_some _
  · intro a ha
    obtain ⟨v, hv, hc, rfl⟩ := (mem_left_game c adj).1 ha
    have := card_move_lt (adj := adj) hv
    refine ⟨_, (mem_left_game _ _).2 ⟨some v, Finset.mem_map_of_mem _ hv, hc, rfl⟩, ?_⟩
    rw [move_map_some]
    exact game_map_some _
  · intro a ha
    obtain ⟨q, hq, hc, rfl⟩ := (mem_right_game _ _).1 ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hq
    simp only [Function.Embedding.some_apply] at hc ⊢
    have := card_move_lt (adj := adj) hv
    refine ⟨_, (mem_right_game c adj).2 ⟨v, hv, hc, rfl⟩, ?_⟩
    rw [move_map_some]
    exact game_map_some _
  · intro a ha
    obtain ⟨v, hv, hc, rfl⟩ := (mem_right_game c adj).1 ha
    have := card_move_lt (adj := adj) hv
    refine ⟨_, (mem_right_game _ _).2 ⟨some v, Finset.mem_map_of_mem _ hv, hc, rfl⟩, ?_⟩
    rw [move_map_some]
    exact game_map_some _
termination_by T.card

/-- **Lemma 1 (hub), value.** If Left has a winning first move in `G` (some `G^L ≥ 0`), the hub
position `G' = {0, G^L | G^R}` equals `G`: the option `0` is dominated. -/
theorem hub_equiv (S : Finset V) (hwin : ∃ a ∈ (game c adj S).left, le zero a) :
    Equiv (game (hubCol c) (hubAdj adj) (hubSet S)) (game c adj S) := by
  -- options of the hub position
  have hL : ∀ a ∈ (game (hubCol c) (hubAdj adj) (hubSet S)).left,
      Equiv a zero ∨ ∃ a0 ∈ (game c adj S).left, Equiv a a0 := by
    intro a ha
    obtain ⟨q, hq, hc, rfl⟩ := (mem_left_game _ _).1 ha
    cases q with
    | none => left; rw [move_hub_none]; exact game_empty_equiv
    | some v =>
      right
      have hv : v ∈ S := by simpa [hubSet] using hq
      refine ⟨_, (mem_left_game c adj).2 ⟨v, hv, hc, rfl⟩, ?_⟩
      rw [move_hub_some]; exact game_map_some _
  have hR : ∀ b ∈ (game (hubCol c) (hubAdj adj) (hubSet S)).right,
      ∃ b0 ∈ (game c adj S).right, Equiv b b0 := by
    intro b hb
    obtain ⟨q, hq, hc, rfl⟩ := (mem_right_game _ _).1 hb
    cases q with
    | none => simp [hubCol] at hc
    | some v =>
      have hv : v ∈ S := by simpa [hubSet] using hq
      refine ⟨_, (mem_right_game c adj).2 ⟨v, hv, hc, rfl⟩, ?_⟩
      rw [move_hub_some]; exact game_map_some _
  have hL' : ∀ a0 ∈ (game c adj S).left,
      ∃ a ∈ (game (hubCol c) (hubAdj adj) (hubSet S)).left, Equiv a a0 := by
    intro a0 ha0
    obtain ⟨v, hv, hc, rfl⟩ := (mem_left_game c adj).1 ha0
    refine ⟨_, (mem_left_game _ _).2 ⟨some v, by simp [hubSet, hv], hc, rfl⟩, ?_⟩
    rw [move_hub_some]; exact game_map_some _
  have hR' : ∀ b0 ∈ (game c adj S).right,
      ∃ b ∈ (game (hubCol c) (hubAdj adj) (hubSet S)).right, Equiv b b0 := by
    intro b0 hb0
    obtain ⟨v, hv, hc, rfl⟩ := (mem_right_game c adj).1 hb0
    refine ⟨_, (mem_right_game _ _).2 ⟨some v, by simp [hubSet, hv], hc, rfl⟩, ?_⟩
    rw [move_hub_some]; exact game_map_some _
  have hGnle : ¬ le (game c adj S) zero := by
    obtain ⟨a, ha, h0a⟩ := hwin
    exact fun h => le_zero_iff.1 h a ha h0a
  constructor
  · rw [le_iff]
    constructor
    · intro a ha hGa
      rcases hL a ha with he | ⟨a0, ha0, he⟩
      · exact hGnle (le_trans hGa he.1)
      · exact not_le_left ha0 (le_trans hGa he.1)
    · intro b0 hb0 hbG
      obtain ⟨b, hb, he⟩ := hR' b0 hb0
      exact not_right_le hb (le_trans he.1 hbG)
  · rw [le_iff]
    constructor
    · intro a0 ha0 hGa
      obtain ⟨a, ha, he⟩ := hL' a0 ha0
      exact not_le_left ha (le_trans hGa he.2)
    · intro b hb hbG
      obtain ⟨b0, hb0, he⟩ := hR b hb
      exact not_right_le hb0 (le_trans he.2 hbG)

omit [DecidableRel adj] in
/-- **Lemma 1 (hub), connectivity.** The hub position is strongly connected. -/
theorem hub_sconn (S : Finset V) : SConn (hubAdj adj) (hubSet S) := by
  have hn : none ∈ hubSet S := by simp [hubSet]
  have to_none : ∀ x ∈ hubSet S, Relation.ReflTransGen
      (fun a b => a ∈ hubSet S ∧ b ∈ hubSet S ∧ hubAdj adj a b) x none := by
    intro x hx
    cases x with
    | none => exact Relation.ReflTransGen.refl
    | some v => exact Relation.ReflTransGen.single ⟨hx, hn, trivial⟩
  have from_none : ∀ y ∈ hubSet S, Relation.ReflTransGen
      (fun a b => a ∈ hubSet S ∧ b ∈ hubSet S ∧ hubAdj adj a b) none y := by
    intro y hy
    cases y with
    | none => exact Relation.ReflTransGen.refl
    | some v => exact Relation.ReflTransGen.single ⟨hn, hy, trivial⟩
  exact fun x hx y hy => (to_none x hx).trans (from_none y hy)

/-! ### Realisations -/

/-- `X` is equal to a position on `k` vertices. -/
def Real (X : SGame) (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (c : W → Bool) (adj : W → W → Prop)
    (_ : DecidableRel adj), Fintype.card W = k ∧ Equiv (game c adj Finset.univ) X

/-- `X` is equal to a strongly connected position on `k` vertices. -/
def RealSC (X : SGame) (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (c : W → Bool) (adj : W → W → Prop)
    (_ : DecidableRel adj), Fintype.card W = k ∧ SConn adj Finset.univ ∧
      Equiv (game c adj Finset.univ) X

/-- `X` is equal to a weakly connected position on `k` vertices. -/
def RealWC (X : SGame) (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (c : W → Bool) (adj : W → W → Prop)
    (_ : DecidableRel adj), Fintype.card W = k ∧ WConn adj Finset.univ ∧
      Equiv (game c adj Finset.univ) X

lemma RealSC.congr {X Y : SGame} {k : ℕ} (h : RealSC X k) (hXY : Equiv X Y) : RealSC Y k := by
  obtain ⟨W, _, _, c, adj, _, hk, hsc, he⟩ := h
  exact ⟨W, _, _, c, adj, _, hk, hsc, he.trans hXY⟩

/-- Colour reversal: a strongly connected realisation of `X` gives one of `-X`. -/
lemma RealSC.neg {X : SGame} {k : ℕ} (h : RealSC X k) : RealSC (SGame.neg X) k := by
  obtain ⟨W, _, _, c, adj, _, hk, hsc, he⟩ := h
  exact ⟨W, _, _, fun v => !c v, adj, _, hk, hsc, (game_not c adj _).trans he.neg⟩

lemma hubSet_univ [Fintype V] : hubSet (Finset.univ : Finset V) = Finset.univ := by
  ext q; cases q <;> simp [hubSet]

/-- **Theorem 2, the hub half.** A position not equal to `0` is equal to a strongly connected
position with one more vertex. -/
theorem sconn_of_ne_zero [Fintype V] (h0 : ¬ Equiv (game c adj Finset.univ) zero) :
    RealSC (game c adj Finset.univ) (Fintype.card V + 1) := by
  by_cases hL : le (game c adj Finset.univ) zero
  · -- Right has a winning first move: reverse colours, add a hub, reverse back
    have hR : ¬ le zero (game c adj Finset.univ) := fun h => h0 ⟨hL, h⟩
    rw [zero_le_iff] at hR
    push Not at hR
    obtain ⟨b, hb, hb0⟩ := hR
    obtain ⟨r, hr, hcr, rfl⟩ := (mem_right_game c adj).1 hb
    set c₂ : V → Bool := fun v => !c v
    have hwin : ∃ a ∈ (game c₂ adj Finset.univ).left, le zero a := by
      refine ⟨_, (mem_left_game c₂ adj).2 ⟨r, hr, by simp [c₂, hcr], rfl⟩, ?_⟩
      have h1 : le zero (SGame.neg (game c adj (move adj Finset.univ r))) := by
        rw [← neg_zero]; exact neg_le_neg_iff.2 hb0
      exact le_trans h1 (game_not c adj _).2
    have hH := hub_equiv (c := c₂) (adj := adj) Finset.univ hwin
    rw [hubSet_univ] at hH
    refine ⟨Option V, inferInstance, inferInstance, fun q => !hubCol c₂ q, hubAdj adj,
      inferInstance, by simp, ?_, ?_⟩
    · rw [← hubSet_univ]; exact hub_sconn _
    · exact (game_not _ _ _).trans (hH.neg.trans ((game_not c adj _).neg.trans
        (neg_neg_equiv _)))
  · -- Left has a winning first move: add a blue hub
    rw [le_zero_iff] at hL
    push Not at hL
    have hH := hub_equiv (c := c) (adj := adj) Finset.univ hL
    rw [hubSet_univ] at hH
    refine ⟨Option V, inferInstance, inferInstance, hubCol c, hubAdj adj, inferInstance,
      by simp, ?_, hH⟩
    rw [← hubSet_univ]; exact hub_sconn _

/-! ### Integers -/

/-- `n` isolated blue vertices make the integer `n`. -/
lemma isolated_equiv {n : ℕ} : ∀ S : Finset (Fin n),
    Equiv (game (fun _ => true) (fun _ _ => False) S) (intG S.card) := by
  intro S
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    have hmove : ∀ v, move (fun _ _ : Fin n => False) S v = S.erase v := by
      intro v; ext w; simp [move, and_comm]
    rcases k with _ | k
    · have hS : S = ∅ := Finset.card_eq_zero.1 h
      subst hS
      exact game_empty_equiv
    · apply congr_equiv
      · intro a ha
        obtain ⟨v, hv, -, rfl⟩ := (mem_left_game _ _).1 ha
        refine ⟨intG k, by simp [intG], ?_⟩
        rw [hmove]
        exact ih k (by omega) (S.erase v) (by rw [Finset.card_erase_of_mem hv, h]; rfl)
      · intro a ha
        simp only [intG, left_mk, List.mem_singleton] at ha
        subst ha
        obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
        refine ⟨_, (mem_left_game _ _).2 ⟨v, hv, rfl, rfl⟩, ?_⟩
        rw [hmove]
        exact ih k (by omega) (S.erase v) (by rw [Finset.card_erase_of_mem hv, h]; rfl)
      · intro b hb
        obtain ⟨v, -, hc, -⟩ := (mem_right_game _ _).1 hb
        simp at hc
      · intro b hb
        simp [intG] at hb

/-- **Theorem 2, integers: `f(n) = n`.** A position equal to `n` lets Left move `n` times in a row,
so it has at least `n` (blue) vertices; `n` isolated blue vertices attain this. -/
theorem f_int (n : ℕ) : IsLeast {k | Real (intG n) k} n := by
  constructor
  · refine ⟨Fin n, inferInstance, inferInstance, fun _ => true, fun _ _ => False, inferInstance,
      by simp, ?_⟩
    have := isolated_equiv (n := n) Finset.univ
    simpa using this
  · rintro k ⟨W, _, _, c, adj, _, hk, he⟩
    have := (int_run n _ he.2).le_card
    have := Finset.card_filter_le (Finset.univ : Finset W) (fun v => c v = true)
    simp only [Finset.card_univ] at this
    omega

/-- **Theorem 2, integers: `f_sc(n) = n + 1` for `n ≥ 2`.** -/
theorem f_sc_int {n : ℕ} (hn : 2 ≤ n) : IsLeast {k | RealSC (intG n) k} (n + 1) := by
  constructor
  · -- the hub on `n` isolated blue vertices
    have hiso := isolated_equiv (n := n) Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hiso
    have hne : ¬ Equiv (game (fun _ : Fin n => true) (fun _ _ => False) Finset.univ) zero := by
      intro h
      have := le_trans hiso.2 h.1
      exact absurd ((intG_le_intG_iff n 0).1 this) (by omega)
    have := sconn_of_ne_zero hne
    simpa using this.congr hiso
  · rintro k ⟨W, _, _, c, adj, _, hk, hsc, he⟩
    have hrun := int_run n _ he.2
    have hblue := hrun.le_card
    have := Finset.card_filter_le (Finset.univ : Finset W) (fun v => c v = true)
    simp only [Finset.card_univ] at this
    by_contra hlt
    have hkn : k = n := by omega
    -- the first vertex of the run has no out-neighbour, so nothing is reachable from it
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hrun with
    | step _ v _ hv hc hrest =>
      have h1 := hrest.le_card
      have h2 := Finset.card_filter_le (move adj Finset.univ v) (fun v => c v = true)
      obtain ⟨w, hw⟩ : ∃ w : W, w ≠ v := by
        by_contra hno
        push Not at hno
        have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hno a).trans (hno b).symm
        omega
      obtain ⟨x, -, hxv, hadj⟩ := hsc.exists_out (Finset.mem_univ v) (Finset.mem_univ w) hw.symm
      have hsub : move adj Finset.univ v ⊆ (Finset.univ.erase v).erase x := by
        intro z hz
        simp only [move, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hz.2 (h ▸ hadj), hz.1⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [hxv]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] at h3
      omega

lemma neg_intG_equiv (n : ℕ) : Equiv (SGame.neg (intG n)) (negInt n) := by
  induction n with
  | zero => rw [intG, negInt, neg_zero]; exact SGame.Equiv.refl _
  | succ n ih =>
    apply congr_equiv
    · intro a ha; simp [intG, neg] at ha
    · intro a ha; simp [negInt] at ha
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_right_neg.1 hb
      simp only [intG, left_mk, List.mem_singleton] at ha
      subst ha
      exact ⟨negInt n, by simp [negInt], ih⟩
    · intro b hb
      simp only [negInt, right_mk, List.mem_singleton] at hb
      subst hb
      exact ⟨SGame.neg (intG n), mem_right_neg.2 ⟨intG n, by simp [intG], rfl⟩, ih⟩

/-- **Theorem 2, negative integers: `f_sc(-n) = n + 1` for `n ≥ 2`** (colour reversal). -/
theorem f_sc_negInt {n : ℕ} (hn : 2 ≤ n) : IsLeast {k | RealSC (negInt n) k} (n + 1) := by
  have hset : {k | RealSC (negInt n) k} = {k | RealSC (intG n) k} := by
    ext k
    constructor
    · intro h
      exact h.neg.congr ((neg_intG_equiv n).symm.neg.trans (neg_neg_equiv _))
    · intro h
      exact h.neg.congr (neg_intG_equiv n)
  rw [hset]
  exact f_sc_int hn

/-! ### Zero -/

/-- The three-vertex example: blue `a = 0`, `b = 1`, red `r = 2`, arcs `r → a → b`. -/
def c3 : Fin 3 → Bool := ![true, true, false]
def adj3 : Fin 3 → Fin 3 → Prop := fun i j => (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1)
instance : DecidableRel adj3 := fun i j => by unfold adj3; infer_instance

/-- The four-vertex example: two `*` pairs `0 ↔ 1`, `2 ↔ 3` (blue `0, 2`), reds `1 ↔ 3`. -/
def c4 : Fin 4 → Bool := ![true, false, true, false]
def adj4 : Fin 4 → Fin 4 → Prop := fun i j =>
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
    (i = 3 ∧ j = 1)
instance : DecidableRel adj4 := fun i j => by unfold adj4; infer_instance

/-- A red move that clears the board wins for Right moving first: `0 ≰ G`. -/
lemma not_zero_le_clear {W : Type} [DecidableEq W] {c : W → Bool} {adj : W → W → Prop}
    [DecidableRel adj] {S : Finset W} {r : W} (hr : r ∈ S) (hc : c r = false)
    (h : move adj S r = ∅) : ¬ le zero (game c adj S) :=
  not_zero_le_of_red hr hc (by rw [h]; exact game_empty_equiv.1)

/-- A blue move that clears the board wins for Left moving first: `G ≰ 0`. -/
lemma not_le_zero_clear {W : Type} [DecidableEq W] {c : W → Bool} {adj : W → W → Prop}
    [DecidableRel adj] {S : Finset W} {v : W} (hv : v ∈ S) (hc : c v = true)
    (h : move adj S v = ∅) : ¬ le (game c adj S) zero :=
  not_le_zero_of_blue_clear hv hc (by rw [h]; exact game_empty_equiv.2)

/-- `{-1, -1/2 | 1} = 0`: Left's moves leave `r` alone or `r → a`; Right's leaves `b`. -/
theorem ex3_equiv : Equiv (game c3 adj3 Finset.univ) zero := by
  constructor
  · rw [le_zero_iff]
    intro a ha
    obtain ⟨v, -, hc, rfl⟩ := (mem_left_game _ _).1 ha
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · rw [show move adj3 Finset.univ 0 = {2} by decide]
      exact not_zero_le_clear (r := 2) (by decide) rfl (by decide)
    · rw [show move adj3 Finset.univ 1 = {0, 2} by decide]
      exact not_zero_le_clear (r := 2) (by decide) rfl (by decide)
    · simp [c3] at hc
  · rw [zero_le_iff]
    intro b hb
    obtain ⟨v, -, hc, rfl⟩ := (mem_right_game _ _).1 hb
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · simp [c3] at hc
    · simp [c3] at hc
    · rw [show move adj3 Finset.univ 2 = {1} by decide]
      exact not_le_zero_clear (v := 1) (by decide) rfl (by decide)

theorem ex3_wconn : WConn adj3 Finset.univ := by
  have to0 : ∀ x : Fin 3, Relation.ReflTransGen
      (fun a b => a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ (adj3 a b ∨ adj3 b a)) x 0 := by
    intro x; fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
  have from0 : ∀ y : Fin 3, Relation.ReflTransGen
      (fun a b => a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ (adj3 a b ∨ adj3 b a)) 0 y := by
    intro y; fin_cases y
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
  exact fun x _ y _ => (to0 x).trans (from0 y)

/-- `{*, * | 1, 1} = 0`. -/
theorem ex4_equiv : Equiv (game c4 adj4 Finset.univ) zero := by
  constructor
  · rw [le_zero_iff]
    intro a ha
    obtain ⟨v, -, hc, rfl⟩ := (mem_left_game _ _).1 ha
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · rw [show move adj4 Finset.univ 0 = {2, 3} by decide]
      exact not_zero_le_clear (r := 3) (by decide) rfl (by decide)
    · simp [c4] at hc
    · rw [show move adj4 Finset.univ 2 = {0, 1} by decide]
      exact not_zero_le_clear (r := 1) (by decide) rfl (by decide)
    · simp [c4] at hc
  · rw [zero_le_iff]
    intro b hb
    obtain ⟨v, -, hc, rfl⟩ := (mem_right_game _ _).1 hb
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · simp [c4] at hc
    · rw [show move adj4 Finset.univ 1 = {2} by decide]
      exact not_le_zero_clear (v := 2) (by decide) rfl (by decide)
    · simp [c4] at hc
    · rw [show move adj4 Finset.univ 3 = {0} by decide]
      exact not_le_zero_clear (v := 0) (by decide) rfl (by decide)

theorem ex4_sconn : SConn adj4 Finset.univ := by
  have to1 : ∀ x : Fin 4, Relation.ReflTransGen
      (fun a b => a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ adj4 a b) x 1 := by
    intro x; fin_cases x
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (b := 3) (by decide)).tail (by decide)
    · exact Relation.ReflTransGen.single (by decide)
  have from1 : ∀ y : Fin 4, Relation.ReflTransGen
      (fun a b => a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ adj4 a b) 1 y := by
    intro y; fin_cases y
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (b := 3) (by decide)).tail (by decide)
    · exact Relation.ReflTransGen.single (by decide)
  exact fun x _ y _ => (to1 x).trans (from1 y)

/-- In a strongly connected position equal to `0` there are at least two blue vertices: with only
one, some red `r → v`, and playing `r` leaves a red-only position, so Right wins moving first. -/
lemma two_blue_of_sconn_zero {W : Type} [Fintype W] [DecidableEq W] {c : W → Bool}
    {adj : W → W → Prop} [DecidableRel adj] [Nonempty W] (hsc : SConn adj Finset.univ)
    (h : Equiv (game c adj Finset.univ) zero) : 2 ≤ (Finset.univ.filter fun v => c v = true).card := by
  obtain ⟨⟨x, -, hx⟩, ⟨y, -, hy⟩⟩ := zero_has_both Finset.univ_nonempty h
  have hxy : y ≠ x := fun e => by rw [e] at hy; simp [hx] at hy
  by_cases hone : ∀ w, c w = true → w = x
  · exfalso
    obtain ⟨a, ⟨-, -, hadj⟩, hax⟩ :=
      exists_step_into (hsc y (Finset.mem_univ _) x (Finset.mem_univ _)) hxy
    have hca : c a = false := by
      by_contra hca; exact hax (hone a (by simpa using hca))
    apply not_zero_le_of_red (Finset.mem_univ a) hca _ h.2
    apply le_zero_of_no_blue
    intro w hw
    simp only [move, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_contra hcw
    have := hone w (by simpa using hcw)
    subst this
    exact hw.2 hadj
  · push Not at hone
    obtain ⟨w, hw, hwx⟩ := hone
    have hsub : ({x, w} : Finset W) ⊆ Finset.univ.filter fun v => c v = true := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hx, hw]
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hwx)] at this

/-- **Theorem 2: `f_sc(0) = 4`** (over nonempty positions). -/
theorem f_sc_zero : IsLeast {k | 0 < k ∧ RealSC zero k} 4 := by
  constructor
  · exact ⟨by norm_num, Fin 4, inferInstance, inferInstance, c4, adj4, inferInstance, by simp,
      ex4_sconn, ex4_equiv⟩
  · rintro k ⟨hk0, W, _, _, c, adj, _, hk, hsc, he⟩
    have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    have hb := two_blue_of_sconn_zero hsc he
    have he' : Equiv (game (fun v => !c v) adj Finset.univ) zero :=
      (game_not c adj _).trans (by rw [← neg_zero]; exact he.neg)
    have hr := two_blue_of_sconn_zero (c := fun v => !c v) hsc he'
    simp only [Bool.not_eq_true'] at hr
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset W)) (fun v => c v = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
    omega

/-- **Theorem 2: `f_c(0) = 3`** (over nonempty positions). -/
theorem f_c_zero : IsLeast {k | 0 < k ∧ RealWC zero k} 3 := by
  constructor
  · exact ⟨by norm_num, Fin 3, inferInstance, inferInstance, c3, adj3, inferInstance, by simp,
      ex3_wconn, ex3_equiv⟩
  · rintro k ⟨hk0, W, _, _, c, adj, _, hk, hwc, he⟩
    have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨⟨x, -, hx⟩, ⟨y, -, hy⟩⟩ := zero_has_both Finset.univ_nonempty he
    have hxy : x ≠ y := fun e => by rw [e] at hx; simp [hy] at hx
    by_contra hlt
    have h2 : Fintype.card W = 2 := by
      have := Finset.card_le_univ ({x, y} : Finset W)
      rw [Finset.card_pair hxy] at this
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      omega
    have huniv : (Finset.univ : Finset W) = {x, y} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, h2, Finset.card_pair hxy])).symm
    obtain ⟨a, ⟨-, -, hadj⟩, hay⟩ :=
      exists_step_into (hwc x (Finset.mem_univ _) y (Finset.mem_univ _)) hxy
    have hax : a = x := by
      have : a ∈ ({x, y} : Finset W) := huniv ▸ Finset.mem_univ a
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    subst hax
    rcases hadj with hxy' | hyx
    · -- the blue tail clears the board
      apply not_le_zero_clear (Finset.mem_univ a) hx _ he.1
      ext z
      have : z ∈ ({a, y} : Finset W) := huniv ▸ Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [move, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_not]
      rcases this with rfl | rfl
      · intro h; exact absurd rfl h
      · intro _; exact hxy'
    · -- the red tail clears the board
      apply not_zero_le_clear (Finset.mem_univ y) hy _ he.2
      ext z
      have : z ∈ ({a, y} : Finset W) := huniv ▸ Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [move, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_not]
      rcases this with rfl | rfl
      · intro _; exact hyx
      · intro h; exact absurd rfl h

/-- **Theorem 2, first sentence (for every position value).** Every Digraph placement position is
equal to a strongly connected one; when its value is not `0`, with exactly one more vertex. -/
theorem sconn_realisation [Fintype V] :
    ∃ k, RealSC (game c adj Finset.univ) k ∧
      (¬ Equiv (game c adj Finset.univ) zero → k = Fintype.card V + 1) := by
  by_cases h0 : Equiv (game c adj Finset.univ) zero
  · exact ⟨4, RealSC.congr ⟨Fin 4, inferInstance, inferInstance, c4, adj4, inferInstance, by simp,
      ex4_sconn, ex4_equiv⟩ h0.symm, fun h => absurd h0 h⟩
  · exact ⟨_, sconn_of_ne_zero h0, fun _ => rfl⟩

/-! ### Section 4: the switches `T(a, b, t)` -/

/-- `Tsw a b t` is the paper's `T(a, b, t + 1)`: `T(a,b,1) = {-a | -b}` and
`T(a,b,t+1) = {-a | -b, T(a,b,t)}`. -/
def Tsw (a b : ℕ) : ℕ → SGame
  | 0 => mk [negInt a] [negInt b]
  | t + 1 => mk [negInt a] [negInt b, Tsw a b t]

@[simp] lemma left_Tsw (a b t : ℕ) : (Tsw a b t).left = [negInt a] := by cases t <;> rfl

lemma not_le_of_left_ge {x y a : SGame} (ha : a ∈ x.left) (h : le y a) : ¬ le x y := fun hxy =>
  (le_iff.1 hxy).1 a ha h

lemma not_le_of_right_le {x y b : SGame} (hb : b ∈ y.right) (h : le b x) : ¬ le x y := fun hxy =>
  (le_iff.1 hxy).2 b hb h

lemma negInt_b_mem_right (a b t : ℕ) : negInt b ∈ (Tsw a b t).right := by
  cases t <;> simp [Tsw]

/-- **Lemma 4 (1)**, first half: `T(a,b,t)` is incomparable with `-a`. -/
theorem T_incomp_a {a b : ℕ} (hab : a ≤ b) (t : ℕ) :
    ¬ le (Tsw a b t) (negInt a) ∧ ¬ le (negInt a) (Tsw a b t) :=
  ⟨not_le_of_left_ge (by simp) (le_refl _),
    not_le_of_right_le (negInt_b_mem_right a b t) ((negInt_le_negInt_iff b a).2 hab)⟩

/-- **Lemma 4 (1)**, second half: `T(a,b,t)` is incomparable with `-b`. -/
theorem T_incomp_b {a b : ℕ} (hab : a ≤ b) (t : ℕ) :
    ¬ le (Tsw a b t) (negInt b) ∧ ¬ le (negInt b) (Tsw a b t) :=
  ⟨not_le_of_left_ge (by simp) ((negInt_le_negInt_iff b a).2 hab),
    not_le_of_right_le (negInt_b_mem_right a b t) (le_refl _)⟩

/-- **Lemma 4 (2)**: `T(a,b,s) ≤ T(a,b,t)` iff `s ≥ t`. -/
theorem T_le_T_iff {a b : ℕ} (hab : a ≤ b) : ∀ s t : ℕ, le (Tsw a b s) (Tsw a b t) ↔ t ≤ s
  | s, 0 => by
    simp only [Nat.zero_le, iff_true]
    rw [le_iff]
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · simp only [left_Tsw, List.mem_singleton] at hx; subst hx; exact (T_incomp_a hab 0).1
    · simp only [Tsw, right_mk, List.mem_singleton] at hy; subst hy; exact (T_incomp_b hab s).2
  | s, t + 1 => by
    rw [le_iff]
    simp only [left_Tsw, List.mem_singleton, forall_eq, Tsw, right_mk, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp]
    rw [T_le_T_iff hab t s]
    constructor
    · rintro ⟨-, -, h⟩; omega
    · intro h
      exact ⟨(T_incomp_a hab (t + 1)).1, (T_incomp_b hab s).2, by omega⟩
termination_by s t => s + t

/-- **Lemma 4 (3)**: if `a ≤ b' < b` then `-b < T(a,b',t)`. -/
theorem negInt_lt_T {a b' b : ℕ} (hab' : a ≤ b') (hb : b' < b) (t : ℕ) :
    le (negInt b) (Tsw a b' t) ∧ ¬ le (Tsw a b' t) (negInt b) := by
  have hba : le (negInt b) (negInt a) := (negInt_le_negInt_iff b a).2 (by omega)
  refine ⟨?_, not_le_of_left_ge (by simp) hba⟩
  rw [le_iff_of_left_nil (left_negInt b)]
  intro y hy
  cases t with
  | zero =>
    simp only [Tsw, right_mk, List.mem_singleton] at hy; subst hy
    rw [negInt_le_negInt_iff]; omega
  | succ t =>
    simp only [Tsw, right_mk, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | rfl
    · rw [negInt_le_negInt_iff]; omega
    · exact not_le_of_left_ge (by simp) hba

/-- **Lemma 5**: if `G` has the sole Left option `-a` and a Right option `-b`, and `a' < a`,
`a' ≤ b`, then `G ≤ -a'`. -/
theorem rev_le {G : SGame} {a b a' : ℕ} (hL : G.left = [negInt a]) (hR : negInt b ∈ G.right)
    (ha : a' < a) (hb : a' ≤ b) : le G (negInt a') := by
  rw [le_iff]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [hL, List.mem_singleton] at hx; subst hx
    rw [negInt_le_negInt_iff]; omega
  · cases a' with
    | zero => simp [negInt, zero] at hy
    | succ a'' =>
      simp only [negInt, right_mk, List.mem_singleton] at hy; subst hy
      exact not_le_of_right_le hR ((negInt_le_negInt_iff b a'').2 (by omega))

/-! ### The closing count -/

lemma sum_succ_id (k : ℕ) : ∑ b ∈ Finset.range k, (b + 1) = (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    ring

lemma sum_tri (k : ℕ) : ∑ b ∈ Finset.range k, (b + 1) * (k - b) = (k + 2).choose 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, mul_one]
    have h : ∑ b ∈ Finset.range k, (b + 1) * (k + 1 - b) =
        ∑ b ∈ Finset.range k, (b + 1) * (k - b) + ∑ b ∈ Finset.range k, (b + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have := Finset.mem_range.1 hb
      rw [show k + 1 - b = (k - b) + 1 by omega]
      ring
    have c1 : (k + 1 + 2).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
      Nat.choose_succ_succ (k + 2) 2
    have c2 : (k + 2).choose 2 = (k + 1) + (k + 1).choose 2 := by
      rw [show (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 from
        Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    rw [h, ih, sum_succ_id, c1, c2]
    ring

/-- **Theorem 3, the count**: `(k+1) + 1 + (k-1) + C(k+1,2) + Σ_{b<k} (b+1)(k-b) = C(k+3,3) + k`
for `k ≥ 1` (the arithmetic only; the family sizes are the paper's). -/
theorem count_identity {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) + 1 + (k - 1) + (k + 1).choose 2 + ∑ b ∈ Finset.range k, (b + 1) * (k - b) =
      (k + 3).choose 3 + k := by
  have c1 : (k + 3).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 :=
    Nat.choose_succ_succ (k + 2) 2
  have c2 : (k + 2).choose 2 = (k + 1) + (k + 1).choose 2 := by
    rw [show (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 from
      Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
  rw [sum_tri, c1, c2]
  omega

end DigraphPlacement

#print axioms DigraphPlacement.hub_equiv
#print axioms DigraphPlacement.hub_sconn
#print axioms DigraphPlacement.sconn_of_ne_zero
#print axioms DigraphPlacement.sconn_realisation
#print axioms DigraphPlacement.int_run
#print axioms DigraphPlacement.f_int
#print axioms DigraphPlacement.f_sc_int
#print axioms DigraphPlacement.f_sc_negInt
#print axioms DigraphPlacement.f_c_zero
#print axioms DigraphPlacement.f_sc_zero
#print axioms DigraphPlacement.T_incomp_a
#print axioms DigraphPlacement.T_incomp_b
#print axioms DigraphPlacement.T_le_T_iff
#print axioms DigraphPlacement.negInt_lt_T
#print axioms DigraphPlacement.rev_le
#print axioms DigraphPlacement.count_identity
