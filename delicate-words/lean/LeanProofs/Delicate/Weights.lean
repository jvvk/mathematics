/-
# The weight of a word

`wt w` is the weight attached to the state of a legal word, in units of `10⁻⁸`, and `0` if the word is
not legal or its state is not live.
-/
import LeanProofs.Delicate.States
import LeanProofs.Delicate.Cert.Small
import LeanProofs.Delicate.Cert.Bridges0
import LeanProofs.Delicate.Cert.Bridges1
import LeanProofs.Delicate.Cert.Bridges2
import LeanProofs.Delicate.Cert.Bridges3

namespace DelicateCompute

open Delicate.Ternary List

theorem sum_words_succ' {M : Type*} [AddCommMonoid M] {n : ℕ} {f : Word → M} :
    ∑ v ∈ words (n + 1), f v = ∑ a : Fin 3, ∑ v ∈ words n, f (a :: v) := by
  rw [words, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
  · intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨v, _, rfl⟩ v' _ h
    exact hab (by simpa using (List.cons.inj h).1.symm)

/-! ### Numbering of live nodes -/

/-- Transition out of the live node with number `k`. -/
def Live.nx (L : Live) (e : Bool) (k : ℕ) : ℕ := if e then L.n1.getD k 0 else L.n0.getD k 0

/-- The numbering `L` belongs to the automaton `A`. -/
structure Numbered (A : Aut) (L : Live) : Prop where
  ix_lt : ∀ v < A.n, A.rk v = 0 → L.ix.getD v 0 < L.M
  lv_ix : ∀ v < A.n, A.rk v = 0 → L.lv.getD (L.ix.getD v 0) 0 = v
  lv_lt : ∀ k < L.M, L.lv.getD k 0 < A.n
  lv_rk : ∀ k < L.M, A.rk (L.lv.getD k 0) = 0
  nx_eq : ∀ k < L.M, ∀ e, L.nx e k =
    if A.rej (L.lv.getD k 0) e = false ∧ A.rk (A.go (L.lv.getD k 0) e) = 0 then
      L.ix.getD (A.go (L.lv.getD k 0) e) 0 else L.M

theorem numbered_of {A : Aut} (h : A.view.ok A = true) : Numbered A A.view := by
  simp only [Live.ok, Bool.and_eq_true, allB_iff, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  refine ⟨fun v hv h0 => ((h.1 v hv).resolve_left (not_not.2 h0)).1,
    fun v hv h0 => ((h.1 v hv).resolve_left (not_not.2 h0)).2, fun k hk => (h.2 k hk).1,
    fun k hk => (h.2 k hk).2, fun k hk e => ?_⟩
  have hk' : k < A.numbering.1.size := hk
  cases e <;> simp only [Live.nx, Aut.view, tab_getD, hk', Aut.liveEdge, ite_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, Bool.false_eq_true, ite_false]

/-! ### The automaton for periods up to 24 -/

/-- What the weights satisfy. -/
structure Weighted (L : Live) (hs : Array ℕ) : Prop where
  low : ∀ k < L.M, 11800000 ≤ hs.getD k 0
  high : ∀ k < L.M, hs.getD k 0 ≤ 100000000
  step : ∀ k < L.M, (hs.getD (L.nx false k) 0 + hs.getD (L.nx true k) 0) * 1000000 ≤
    1301939 * hs.getD k 0
  size : hs.size = L.M

/-- Everything that the compiled checks say about the small automaton. -/
structure SmallCert (d : ℕ) (A : Aut) (L : Live) (hs : Array ℕ) : Prop where
  eq : A = build d ∧ L = (build d).view ∧ hs = (build d).view.weights
  root : A.rk 0 ≠ 0
  good : A.Good d
  ranked : Aut.Ranked A
  numbered : Numbered A L
  preds : Aut.Preds A
  weighted : Weighted L hs
  squares_live : dfs (sqLive A) (46 - 2) 2 [1, 0] = true
  squares_sum : decide (6 * dfsSum (sqTerm A L hs (tab 47 sqCoef)) 44 2 [1, 0] * 10 < 4 * 10 ^ 36) = true
  bridges : ∀ t < L.M, bridgeOk A L hs loC hiC t = true

/-- The tables are hidden behind an existential statement, so that nothing ever evaluates them. -/
theorem exists_smallCert {d : ℕ} (h : smallOk d = true) (h1 : squaresLiveOk d = true)
    (h2 : squaresSumOk d = true) (hb : ∀ i < 4, bridgesOk d (i * 1000) 1000 = true) :
    ∃ A L hs, SmallCert d A L hs := by
  refine ⟨build d, (build d).view, (build d).view.weights, ?_⟩
  simp only [smallOk, Bool.and_eq_true, bne_iff_ne, allB_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨rfl, rfl, rfl⟩, h0, Aut.good_of_ok h3, Aut.ranked_of h4, numbered_of h5, Aut.preds_of h6, ?_, h1, h2, ?_⟩
  · simp only [Live.weightsOk, Bool.and_eq_true, allB_iff, decide_eq_true_eq, beq_iff_eq] at h7
    exact ⟨fun k hk => (h7.1 k hk).1.1.1.1, fun k hk => (h7.1 k hk).1.1.1.2,
      fun k hk => (h7.1 k hk).1.1.2, h7.2⟩
  · intro t ht
    have := hb (t / 1000) (by omega)
    simp only [bridgesOk, allB_iff, Bool.or_eq_true, decide_eq_true_eq] at this
    have := this (t % 1000) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod' t 1000] at this
    exact this.resolve_left (by omega)

theorem cert24 : ∃ A L hs, SmallCert 24 A L hs :=
  exists_smallCert small_ok squares_live_ok squares_sum_ok fun i hi => by
    interval_cases i
    exacts [bridges_ok_0, bridges_ok_1, bridges_ok_2, bridges_ok_3]

/-- The automaton for periods up to 24, its live part and its weights. -/
noncomputable def A24 : Aut := cert24.choose
noncomputable def L24 : Live := cert24.choose_spec.choose
noncomputable def hs24 : Array ℕ := cert24.choose_spec.choose_spec.choose
theorem facts24 : SmallCert 24 A24 L24 hs24 := cert24.choose_spec.choose_spec.choose_spec

theorem root24 : A24.rk 0 ≠ 0 := facts24.root
theorem good24 : A24.Good 24 := facts24.good
theorem ranked24 : Aut.Ranked A24 := facts24.ranked
theorem numbered24 : Numbered A24 L24 := facts24.numbered
theorem preds24 : Aut.Preds A24 := facts24.preds
theorem weighted24 : Weighted L24 hs24 := facts24.weighted

/-- Weight of a node. -/
noncomputable def nw (v : ℕ) : ℕ := nodeWt A24 L24 hs24 v

theorem nw_live {v : ℕ} (h : A24.rk v = 0) : nw v = hs24.getD (L24.ix.getD v 0) 0 := by
  simp [nw, nodeWt, h]

theorem nw_dead {v : ℕ} (h : A24.rk v ≠ 0) : nw v = 0 := by simp [nw, nodeWt, h]

theorem hs24_out {k : ℕ} (h : L24.M ≤ k) : hs24.getD k 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [weighted24.size]; exact h)]; rfl

theorem hs24_nx {k : ℕ} (hk : k < L24.M) (e : Bool) : hs24.getD (L24.nx e k) 0 =
    if A24.rej (L24.lv.getD k 0) e = false then nw (A24.go (L24.lv.getD k 0) e) else 0 := by
  rw [numbered24.nx_eq k hk e]
  by_cases h1 : A24.rej (L24.lv.getD k 0) e = false
  · by_cases h2 : A24.rk (A24.go (L24.lv.getD k 0) e) = 0
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, nw_live h2]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_left h1, nw_dead h2, hs24_out le_rfl]
  · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, hs24_out le_rfl]

theorem nw_low {v : ℕ} (hv : v < A24.n) (h : A24.rk v = 0) : 11800000 ≤ nw v := by
  rw [nw_live h]; exact weighted24.low _ (numbered24.ix_lt v hv h)

theorem nw_high {v : ℕ} (hv : v < A24.n) : nw v ≤ 100000000 := by
  by_cases h : A24.rk v = 0
  · rw [nw_live h]; exact weighted24.high _ (numbered24.ix_lt v hv h)
  · simp [nw_dead h]

theorem nw_step {v : ℕ} (hv : v < A24.n) (h : A24.rk v = 0) :
    ((if A24.rej v false = false then nw (A24.go v false) else 0) +
      (if A24.rej v true = false then nw (A24.go v true) else 0)) * 1000000 ≤ 1301939 * nw v := by
  have hk := numbered24.ix_lt v hv h
  have := weighted24.step _ hk
  rwa [hs24_nx hk, hs24_nx hk, numbered24.lv_ix v hv h, ← nw_live h] at this

open Classical in
/-- Weight of a word, in units of `10⁻⁸`. -/
noncomputable def wt (w : Word) : ℕ := if Legal 24 w then nw (A24.st w) else 0

/-- Weight of a word. -/
noncomputable def hh (w : Word) : ℚ := wt w / 100000000

theorem wt_pos {w : Word} : 0 < wt w ↔ Legal 24 w ∧ A24.rk (A24.st w) = 0 := by
  unfold wt
  split
  case isTrue h =>
    constructor
    · intro h1
      refine ⟨h, ?_⟩
      by_contra h2
      rw [nw_dead h2] at h1; omega
    · intro h1
      have := nw_low (good24.st_lt w) h1.2; omega
  case isFalse h => simp [h]

theorem hh_pos {w : Word} : 0 < hh w ↔ Legal 24 w ∧ A24.rk (A24.st w) = 0 := by
  rw [← wt_pos, hh]
  constructor
  · intro h; by_contra h0
    have : wt w = 0 := by omega
    simp [this] at h
  · intro h; have : (0 : ℚ) < wt w := by exact_mod_cast h
    positivity

theorem hh_nonneg (w : Word) : 0 ≤ hh w := by unfold hh; positivity

theorem hh_le_one (w : Word) : hh w ≤ 1 := by
  have : wt w ≤ 100000000 := by
    unfold wt; split
    exacts [nw_high (good24.st_lt w), by omega]
  have : (wt w : ℚ) ≤ 100000000 := by exact_mod_cast this
  rw [hh, div_le_one (by norm_num)]; exact this

theorem hh_low {w : Word} (h : 0 < hh w) : 118 / 1000 ≤ hh w := by
  obtain ⟨h1, h2⟩ := hh_pos.1 h
  have : 11800000 ≤ wt w := by
    rw [wt, ite_eq_left h1]; exact nw_low (good24.st_lt w) h2
  have : (11800000 : ℚ) ≤ wt w := by exact_mod_cast this
  rw [hh, le_div_iff₀ (by norm_num)]; linarith

/-- A word of positive weight has at least two letters. -/
theorem hh_ends {w : Word} (h : 0 < hh w) : ∃ l a b, w = l ++ [a, b] := by
  have h0 := (hh_pos.1 h).2
  rcases w.eq_nil_or_concat with rfl | ⟨w, b, rfl⟩
  · exact absurd h0 root24
  rcases w.eq_nil_or_concat with rfl | ⟨w, a, rfl⟩
  · exact absurd h0 root24
  · exact ⟨w, a, b, by simp⟩

theorem sum_letters {M : Type*} [AddCommMonoid M] (a b : Letter) (h : a ≠ b) (F : Bool → M) :
    ∑ c, (if b ≠ c then F (a != c) else 0) = F false + F true := by
  fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_three, add_comm]

theorem wt_snoc {l : Word} {a b : Letter} (h : Legal 24 (l ++ [a, b])) (c : Letter) :
    wt (l ++ [a, b] ++ [c]) = if b ≠ c then
      (if A24.rej (A24.st (l ++ [a, b])) (a != c) = false then
        nw (A24.go (A24.st (l ++ [a, b])) (a != c)) else 0) else 0 := by
  rw [wt, Aut.st_snoc]
  simp only [good24.legal_snoc (by norm_num), h, true_and]
  by_cases h1 : b = c
  · simp [h1]
  · by_cases h2 : A24.rej (A24.st (l ++ [a, b])) (a != c) = false <;> simp [h1, h2]

theorem ends_ne {d : ℕ} (hd : 1 ≤ d) {l : Word} {a b : Letter} (h : Legal d (l ++ [a, b])) : a ≠ b :=
  (isChain_cons_cons.1 (show Adj [a, b] from
    (legal_adj hd h).infix ⟨l, [], by rw [append_nil]⟩)).1

theorem hh_step {w : Word} (h : 0 < hh w) : ∑ c, hh (w ++ [c]) ≤ H * hh w := by
  obtain ⟨l, a, b, rfl⟩ := hh_ends h
  obtain ⟨h1, h2⟩ := hh_pos.1 h
  have key : (∑ c, wt (l ++ [a, b] ++ [c])) * 1000000 ≤ 1301939 * wt (l ++ [a, b]) := by
    simp only [wt_snoc h1]
    rw [sum_letters a b (ends_ne (by norm_num) h1) fun e =>
      if A24.rej (A24.st (l ++ [a, b])) e = false then nw (A24.go (A24.st (l ++ [a, b])) e) else 0,
      wt, ite_eq_left h1]
    exact nw_step (good24.st_lt _) h2
  have key' : (∑ c, (wt (l ++ [a, b] ++ [c]) : ℚ)) * 1000000 ≤ 1301939 * wt (l ++ [a, b]) := by
    exact_mod_cast key
  simp only [hh, H]
  rw [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith

theorem hh_live {w v : Word} (h : Legal 24 (w ++ v)) (hw : 100 ≤ w.length) (hv : 98 ≤ v.length) :
    0 < hh w :=
  hh_pos.2 ⟨h.infix ⟨[], v, by simp⟩, good24.live (by norm_num) ranked24 h hw hv⟩

theorem hh_local {w w' s : Word} (h : Legal 24 w) (h' : Legal 24 w') (hs : 47 ≤ s.length)
    (h1 : s <:+ w) (h2 : s <:+ w') : hh w = hh w' := by
  rw [hh, hh, wt, wt, ite_eq_left h, ite_eq_left h', good24.st_congr preds24 hs h1 h2]

/-! ### Minimal squares of periods 25 to 46 -/

theorem legal_of_minSq {u : Word} (h : MinSq u) (hu : 25 ≤ u.length) : Legal 24 (u ++ u) :=
  fun v hv hl hs => h.2 v hv (by omega) hs

theorem hh_square {u : Word} (h : MinSq u) (h1 : 25 ≤ u.length) (h2 : u.length ≤ 46) :
    0 < hh (u ++ u) ∧ 0 < hh (u ++ u).reverse := by
  have hL := legal_of_minSq h h1
  obtain ⟨σ, hσ⟩ := dfs_minSq (d := 46) facts24.squares_live h (by omega) h2
  have hm := minB_of (minSq_map h σ)
  rw [length_map] at hm
  simp only [sqLive, hm, reverse_reverse, ← map_append, bits_map, Bool.not_true, Bool.or_false,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hσ
  obtain ⟨h3, h4⟩ := hσ.resolve_left (by omega)
  refine ⟨hh_pos.2 ⟨hL, h3⟩, hh_pos.2 ⟨hL.reverse, ?_⟩⟩
  rw [Aut.st, bits_reverse]; exact h4

end DelicateCompute
