/-
# The automaton that tracks short cubes

The tables built by `buildC` that pass the check `okC` reject exactly the binary words that contain a
cube of period at most `d`.
-/
import LeanProofs.Delicate.Automaton
import LeanProofs.Delicate.CubeFreeEst
import DelicateCompute.Cubes

namespace DelicateCompute

open Delicate.Binary List

/-! ### Searching for cubes -/

theorem preB_spec : ∀ (p : ℕ) (l r : Word), preB p l r = true → ∃ s, r = l.take p ++ s ∧ p ≤ l.length
  | 0, l, r, _ => ⟨r, by simp, by simp⟩
  | p + 1, [], r, h => by simp [preB] at h
  | p + 1, a :: l, [], h => by simp [preB] at h
  | p + 1, a :: l, b :: r, h => by
    simp only [preB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨s, hs, hl⟩ := preB_spec p l r h.2
    exact ⟨s, by simp [h.1, hs], by simpa using hl⟩

/-- A word whose first `2p` letters repeat `p` places later starts with a cube. -/
theorem cube_of_shift {w s : Word} {q : ℕ} (h : w.drop q = w.take (2 * q) ++ s)
    (hl : 2 * q ≤ w.length) : w = w.take q ++ w.take q ++ w.take q ++ s := by
  have h1 : w.take (2 * q) = w.take q ++ w.take q := by
    rw [two_mul, take_add, h, take_append_of_le_length (by simp; omega), take_take]
    congr 2; omega
  nth_rewrite 1 [← take_append_drop q w]
  rw [h, h1]; simp

theorem frontC_spec (w : Word) : ∀ (k p : ℕ), frontC k p w (w.drop p) = true →
    ∃ q, p ≤ q ∧ q < p + k ∧ q ≤ w.length ∧ w.take q ++ w.take q ++ w.take q <+: w
  | 0, p, h => by simp [frontC] at h
  | k + 1, p, h => by
    rw [frontC.eq_def, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨s, hs, hl⟩ := preB_spec _ _ _ h
      exact ⟨p, le_rfl, by omega, by omega, s, (cube_of_shift hs hl).symm⟩
    · cases hd : w.drop p with
      | nil => simp [hd] at h
      | cons a r =>
        have : r = w.drop (p + 1) := by rw [← tail_drop, hd, tail_cons]
        rw [hd] at h
        simp only [this] at h
        obtain ⟨q, h1, h2, h3⟩ := frontC_spec w k (p + 1) h
        exact ⟨q, by omega, by omega, h3⟩

theorem endsCube_spec {k : ℕ} {w : Word} (h : endsCube k w = true) :
    ∃ v : Word, v ≠ [] ∧ v.length ≤ k ∧ v ++ v ++ v <:+ w.reverse := by
  rw [endsCube, ← drop_one] at h
  obtain ⟨q, h1, h2, h3, h4⟩ := frontC_spec w k 1 h
  refine ⟨(w.take q).reverse, ?_, by simp only [length_reverse, length_take]; omega, ?_⟩
  · intro h; have := congrArg length h; simp only [length_reverse, length_take, length_nil] at this; omega
  · rw [← reverse_append, ← reverse_append, ← append_assoc]; exact reverse_suffix.2 h4

theorem appendOkC_of (k : ℕ) : ∀ (u w : Word),
    (∀ s, s ≠ [] → s <+: u → endsCube k (s.reverse ++ w) = false) → appendOkC k w u = true
  | [], _, _ => rfl
  | c :: u, w, h => by
    rw [appendOkC, Bool.and_eq_true]
    refine ⟨by simpa using h [c] (by simp) ⟨u, rfl⟩, appendOkC_of k u _ fun s _ hs => ?_⟩
    simpa using h (c :: s) (by simp) ((prefix_cons_inj c).2 hs)

/-- `u ++ u ++ u` contains no cube of smaller period. -/
def MinCube (u : Word) : Prop :=
  u ≠ [] ∧ ∀ v : Word, v ≠ [] → v.length < u.length → ¬ v ++ v ++ v <:+: u ++ u ++ u

theorem minC_of {u : Word} (h : MinCube u) : minC u.length u.reverse = true := by
  have hu : 0 < u.length := length_pos_iff.2 h.1
  refine appendOkC_of _ _ _ fun s _ hs => ?_
  rw [reverse_reverse] at hs
  by_contra hc
  obtain ⟨v, h1, h2, h3⟩ := endsCube_spec (by simpa using hc)
  refine h.2 v h1 (by omega) (h3.isInfix.trans ?_)
  rw [reverse_append, reverse_reverse, reverse_reverse]
  obtain ⟨t, ht⟩ := hs
  exact ⟨[], t, by rw [nil_append, append_assoc, ht, append_assoc]⟩

theorem minCube_cubeFree {u : Word} (h : MinCube u) : CubeFree u := by
  intro v hv hs
  have h1 := hs.length_le
  have h2 : 0 < v.length := length_pos_iff.2 hv
  simp only [length_append] at h1
  exact h.2 v hv (by omega) (hs.trans ⟨[], u ++ u, by simp⟩)

theorem dfsC_spec {chk : ℕ → List Bool → Bool} : ∀ (k p : ℕ) (rw : Word), dfsC chk k p rw = true →
    ∀ s : Word, s.length ≤ k → CubeFree (s ++ rw).reverse → chk (p + s.length) (s ++ rw) = true
  | 0, p, rw, h, s, hs, _ => by
    obtain rfl : s = [] := by simpa using hs
    simpa [dfsC] using h
  | k + 1, p, rw, h, s, hs, hf => by
    simp only [dfsC, Bool.and_eq_true] at h
    rcases s.eq_nil_or_concat with rfl | ⟨s, c, rfl⟩
    · simpa using h.1
    · have hc := all_eq_true.1 h.2 c (by cases c <;> simp)
      simp only [concat_eq_append, append_assoc, singleton_append, length_append, length_singleton]
        at hs hf ⊢
      rw [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · obtain ⟨v, h1, _, h3⟩ := endsCube_spec hc
        refine absurd (h3.isInfix.trans ?_) (hf v h1)
        rw [reverse_append]
        exact ⟨[], s.reverse, by simp⟩
      · have := dfsC_spec k (p + 1) (c :: rw) hc s (by omega) hf
        rwa [show p + (s.length + 1) = p + 1 + s.length by omega]

/-! ### The automaton -/

namespace Aut
variable {A : Aut} {d : ℕ}

/-- The automaton tracks the cubes of period from 1 to `d`. -/
structure GoodC (A : Aut) (d : ℕ) : Prop extends Tree A where
  own_ok : ∀ v < A.n, ∀ e, A.own v e = true → isCube d ((e :: A.rstr (3 * d) v).reverse) = true
  complete : dfsC A.rootOkC d 0 [] = true

theorem goodC_of_ok (h : A.okC d = true) : GoodC A d := by
  simp only [okC, Bool.and_eq_true, decide_eq_true_eq, allB_iff] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have ho : ∀ v < A.n, ∀ e, A.ownOkC d v e = true := by
    intro v hv e; cases e
    exacts [(h1 v hv).1.2, (h1 v hv).2]
  refine ⟨tree_of h0 (fun v hv => (h1 v hv).1.1.1.1) ?_,
    fun v hv e h => by simpa [ownOkC, h] using ho v hv e, h2⟩
  intro v hv e; cases e
  exacts [(h1 v hv).1.1.1.2, (h1 v hv).1.1.2]

theorem cube_of_pat {π w : Word} (h : isCube d π = true) (hs : π <:+: w) : ¬ Legal d w := by
  simp only [isCube, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  set p := π.length / 3
  have h5 := cube_of_shift (w := π) (s := []) (q := p) (by simpa using h4.symm) (by omega)
  intro hL
  refine hL (π.take p) ?_ (by simp; omega) ?_
  · intro h; have := congrArg length h; simp only [length_take, length_nil] at this; omega
  · rw [append_nil] at h5; rwa [← h5]

/-- **The automaton rejects exactly the words with a cube of period at most `d`.** -/
theorem GoodC.legal_iff (G : GoodC A d) {w : Word} : Legal d w ↔ A.acc 0 w = true := by
  constructor
  · refine fun h => (acc_iff _ _).2 fun β₁ e β₂ hb => ?_
    by_contra hc
    have hL := G.ls_run β₁
    obtain ⟨m, h1, h2, h3⟩ := (G.rej_iff _ hL.1 e).1 (by simpa using hc)
    refine cube_of_pat (G.own_ok m h1 e h3) ?_ h
    have h4 := (prefix_cons_inj e).2 (((G.rstr_prefix (3 * d) h1).trans h2).trans hL.2.1)
    have h5 := reverse_suffix.2 h4
    rw [hb]
    exact h5.isInfix.trans ⟨[], β₂, by simp⟩
  · rintro h u
    induction hn : u.length using Nat.strong_induction_on generalizing u with
    | _ n ih =>
      intro hu hud hs
      have hm : MinCube u := ⟨hu, fun v hv hl hvs => ih _ (hn ▸ hl) v rfl hv (by omega) (hvs.trans hs)⟩
      have hσ := dfsC_spec _ _ _ G.complete u.reverse (by simp; omega)
        (by simpa using minCube_cubeFree hm)
      simp only [rootOkC, append_nil, length_reverse, zero_add, minC_of hm, reverse_reverse,
        Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq, length_eq_zero_iff] at hσ
      obtain ⟨m, h3, β', e, h4, h5, h6⟩ := G.walkOwn_spec _ _ G.pos (hσ.resolve_left hu)
      obtain ⟨β₁, β₂, hb⟩ := hs
      rw [h4] at hb
      have := (acc_iff _ _).1 h (β₁ ++ β') e β₂ (by rw [← hb]; simp)
      have hL := G.ls_run (β₁ ++ β')
      rw [(G.rej_iff _ hL.1 e).2 ⟨m, h3, hL.2.2 m h3 (by rw [h5]; simp), h6⟩] at this
      exact absurd this (by simp)

end Aut
end DelicateCompute
