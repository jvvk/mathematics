/-
# States of words

The state of a word in the automaton, the margins that make a state live, and the extension of a live
state by arbitrarily long legal contexts.
-/
import LeanProofs.Delicate.Automaton

namespace DelicateCompute

open Delicate.Ternary List

namespace Aut
variable {A : Aut} {d : ℕ}

/-- State of a word. -/
def st (A : Aut) (w : Word) : ℕ := A.run 0 (bits w)

theorem Good.st_lt (G : Good A d) (w : Word) : A.st w < A.n := (G.ls_run _).1

theorem Good.run_lt (G : Good A d) (β : List Bool) : ∀ {v : ℕ}, v < A.n → A.run v β < A.n := by
  induction β with
  | nil => exact fun h => h
  | cons e β ih => exact fun h => ih (G.go_lt _ h e)

theorem adj_append {l : Word} {a b : Letter} {r : Word} :
    Adj (l ++ [a, b] ++ r) ↔ Adj (l ++ [a, b]) ∧ Adj (a :: b :: r) := by
  have h : ∀ l' : Word, Adj (l' ++ [b] ++ r) ↔ Adj (l' ++ [b]) ∧ Adj (b :: r) := by
    intro l'
    have := isChain_split (R := (· ≠ ·)) (c := b) (l₁ := l') (l₂ := r)
    simpa [Adj] using this
  have := h (l ++ [a])
  have h2 : l ++ [a, b] = l ++ [a] ++ [b] := by simp
  rw [h2, this, show Adj (a :: b :: r) ↔ a ≠ b ∧ Adj (b :: r) from isChain_cons_cons]
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨h3, ?_, h4⟩
    have : Adj [a, b] := h3.infix ⟨l, [], by simp⟩
    exact (isChain_cons_cons.1 this).1
  · exact fun ⟨h3, _, h4⟩ => ⟨h3, h4⟩

theorem st_append (l : Word) (a b : Letter) (r : Word) :
    A.st (l ++ [a, b] ++ r) = A.run (A.st (l ++ [a, b])) (bits (a :: b :: r)) := by
  have := bits_split l a b r
  rw [st, st, ← run_append, ← this]; simp

/-- What follows a word depends on its last two letters and its state only. -/
theorem Good.legal_append (G : Good A d) (hd : 1 ≤ d) {l : Word} {a b : Letter} {r : Word} :
    Legal d (l ++ [a, b] ++ r) ↔ Legal d (l ++ [a, b]) ∧ Adj (a :: b :: r) ∧
      A.acc (A.st (l ++ [a, b])) (bits (a :: b :: r)) = true := by
  rw [G.legal_iff hd, G.legal_iff hd, adj_append]
  have : bits (l ++ [a, b] ++ r) = bits (l ++ [a, b]) ++ bits (a :: b :: r) := by
    rw [← bits_split]; simp
  rw [this, acc_append, Bool.and_eq_true, st]
  tauto

theorem Good.replace (G : Good A d) (hd : 1 ≤ d) {l l' : Word} {a b : Letter}
    (h : Legal d (l ++ [a, b])) (h' : Legal d (l' ++ [a, b]))
    (hs : A.st (l ++ [a, b]) = A.st (l' ++ [a, b])) (r : Word) :
    (Legal d (l ++ [a, b] ++ r) ↔ Legal d (l' ++ [a, b] ++ r)) ∧
      A.st (l ++ [a, b] ++ r) = A.st (l' ++ [a, b] ++ r) := by
  rw [G.legal_append hd, G.legal_append hd, st_append, st_append, hs]
  exact ⟨by tauto, rfl⟩

theorem Good.legal_snoc (G : Good A d) (hd : 1 ≤ d) {l : Word} {a b c : Letter} :
    Legal d (l ++ [a, b] ++ [c]) ↔ Legal d (l ++ [a, b]) ∧ b ≠ c ∧
      A.rej (A.st (l ++ [a, b])) (a != c) = false := by
  rw [G.legal_append hd]
  refine and_congr_right fun h => ?_
  have : a ≠ b := (isChain_cons_cons.1 (show Adj [a, b] from (legal_adj hd h).infix ⟨l, [], by rw [append_nil]⟩)).1
  simp [Adj, acc, this]

theorem st_snoc (l : Word) (a b c : Letter) :
    A.st (l ++ [a, b] ++ [c]) = A.go (A.st (l ++ [a, b])) (a != c) := by
  rw [st_append]; simp [run]

/-! ### Margins -/

/-- Conditions on the ranks of deleted nodes. -/
structure Ranked (A : Aut) : Prop where
  le : ∀ v < A.n, A.rk v ≤ 98
  out : ∀ v < A.n, A.rk v ≠ 0 → A.kind.getD v false = true → ∀ e, A.rej v e = false →
    A.rk (A.go v e) ≠ 0 ∧ A.rk (A.go v e) < A.rk v
  inn : ∀ v < A.n, ∀ e, A.rej v e = false → A.rk (A.go v e) ≠ 0 →
    A.kind.getD (A.go v e) false = false → A.rk v ≠ 0 ∧ A.rk v < A.rk (A.go v e)

theorem ranked_of (h : ∀ v < A.n, A.rankOk v = true) : Ranked A := by
  refine ⟨fun v hv => ?_, fun v hv h0 hk e he => ?_, fun v hv e he h0 hk => ?_⟩ <;>
    have := h v hv <;>
    simp only [rankOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', bne_iff_ne] at this
  · exact this.1.1
  · rcases this.1.2 with (h1 | h1) | h1
    · exact absurd h1 h0
    · rw [hk] at h1; exact absurd h1 (by simp)
    · cases e
      · exact h1.1.resolve_left (by simp [he])
      · exact h1.2.resolve_left (by simp [he])
  · cases e
    · have := this.2.1
      simp only [he, h0, hk] at this
      simpa using this
    · have := this.2.2
      simp only [he, h0, hk] at this
      simpa using this

theorem Good.short_out (G : Good A d) (R : Ranked A) : ∀ (γ : List Bool) (v : ℕ), v < A.n →
    A.rk v ≠ 0 → A.kind.getD v false = true → A.acc v γ = true → γ.length < A.rk v
  | [], _, _, h, _, _ => Nat.pos_of_ne_zero h
  | e :: γ, v, hv, h0, hk, ha => by
    simp only [acc, Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨h1, h2⟩ := R.out v hv h0 hk e ha.1
    have hk' : A.kind.getD (A.go v e) false = true := by
      by_contra hc
      have := R.inn v hv e ha.1 h1 (by simpa using hc)
      omega
    have := G.short_out R γ _ (G.go_lt v hv e) h1 hk' ha.2
    rw [length_cons]; omega

theorem Good.short_in (G : Good A d) (R : Ranked A) (β : List Bool) : A.acc 0 β = true →
    A.rk (A.run 0 β) ≠ 0 → A.kind.getD (A.run 0 β) false = false → β.length < A.rk (A.run 0 β) := by
  induction β using reverseRecOn with
  | nil => exact fun _ h _ => Nat.pos_of_ne_zero h
  | append_singleton β e ih =>
    intro ha h0 hk
    rw [acc_append, Bool.and_eq_true] at ha
    have hr : A.rej (A.run 0 β) e = false := by simpa [acc] using ha.2
    have hv := (G.ls_run β).1
    rw [run_append] at h0 hk ⊢
    obtain ⟨h1, h2⟩ := R.inn _ hv e hr h0 hk
    have hk' : A.kind.getD (A.run 0 β) false = false := by
      by_contra hc
      have := (R.out _ hv h1 (by simpa using hc) e hr).2
      omega
    have := ih ha.1 h1 hk'
    change _ < A.rk (A.go (A.run 0 β) e)
    rw [length_append, length_singleton]; omega

/-- With 100 letters on both sides the state is live. -/
theorem Good.live (G : Good A d) (hd : 1 ≤ d) (R : Ranked A) {w v : Word} (h : Legal d (w ++ v))
    (hw : 100 ≤ w.length) (hv : 98 ≤ v.length) : A.rk (A.st w) = 0 := by
  obtain ⟨l, a, b, rfl⟩ : ∃ l a b, w = l ++ [a, b] := by
    rcases w.eq_nil_or_concat with rfl | ⟨w, b, rfl⟩
    · simp at hw
    rcases w.eq_nil_or_concat with rfl | ⟨w, a, rfl⟩
    · simp at hw
    · exact ⟨w, a, b, by simp⟩
  by_contra h0
  have hlt := G.st_lt (l ++ [a, b])
  have hle := R.le _ hlt
  obtain ⟨h1, -, h2⟩ := (G.legal_append hd).1 h
  have h3 := ((G.legal_iff hd).1 h1).2
  cases hk : A.kind.getD (A.st (l ++ [a, b])) false
  · have := G.short_in R _ h3 h0 hk
    rw [bits_length] at this
    change _ < A.rk (A.st _) at this
    omega
  · have := G.short_out R _ _ hlt h0 hk h2
    rw [bits_length] at this
    simp only [length_cons] at this
    omega

/-! ### Extending a context -/

/-- Strings of the tree are legal and live nodes have live predecessors. -/
structure Preds (A : Aut) : Prop where
  depth : ∀ v < A.n, (A.rstr 46 v).length ≤ 45
  tree : ∀ v < A.n, v ≠ 0 → A.rej (A.pa v) (A.la v) = false
  pred : ∀ v < A.n, A.rk v = 0 → ∃ u < A.n, ∃ e, A.rk u = 0 ∧ A.rej u e = false ∧ A.go u e = v

theorem preds_of {p : Array ℕ × Array Bool} (h : ∀ v < A.n, A.predOk p v = true) : Preds A := by
  refine ⟨fun v hv => ?_, fun v hv h0 => ?_, fun v hv h0 => ?_⟩ <;>
    have := h v hv <;>
    simp only [predOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', bne_iff_ne] at this
  · exact this.1.1
  · exact this.1.2.resolve_left h0
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this.2.resolve_left (not_not.2 h0)
    exact ⟨_, h1, _, h2, h3, h4⟩

theorem Good.tree_acc (G : Good A d) (P : Preds A) : ∀ v < A.n,
    A.run 0 (A.rs v).reverse = v ∧ A.acc 0 (A.rs v).reverse = true := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases h0 : v = 0
    · subst h0; simp [run, acc]
    · have h1 := G.pa_lt v hv h0
      obtain ⟨h2, h3⟩ := ih _ h1 (by omega)
      rw [G.rs_eq hv h0, reverse_cons, run_append, acc_append, h2, h3]
      exact ⟨by simpa [run] using G.go_pa v hv h0, by simpa [acc] using P.tree v hv h0⟩

theorem Good.exists_context (G : Good A d) (hd : 1 ≤ d) (P : Preds A) (k : ℕ) : ∀ v < A.n,
    A.rk v = 0 → ∀ x y : Letter, x ≠ y →
    ∃ l : Word, Legal d (l ++ [x, y]) ∧ k ≤ l.length ∧ A.st (l ++ [x, y]) = v := by
  induction k with
  | zero =>
    intro v hv _ x y hxy
    obtain ⟨l, hl⟩ := dec_eq y x (A.rs v)
    have h1 := adj_dec y x (A.rs v) hxy.symm
    have h2 := bits_dec y x (A.rs v) hxy.symm
    rw [hl] at h1 h2
    have h3 : bits (l.reverse ++ [x, y]) = (A.rs v).reverse := by
      rw [← h2, ← bits_reverse]; simp
    refine ⟨l.reverse, (G.legal_iff hd).2 ⟨?_, ?_⟩, by simp, ?_⟩
    · have : Adj (y :: x :: l).reverse := by
        rw [Adj, isChain_reverse]
        exact h1.imp fun _ _ h => Ne.symm h
      simpa using this
    · rw [h3]; exact (G.tree_acc P v hv).2
    · rw [st, h3]; exact (G.tree_acc P v hv).1
  | succ k ih =>
    intro v hv h0 x y hxy
    obtain ⟨u, hu, e, h1, h2, h3⟩ := P.pred v hv h0
    have hne := ne_nxt y x e hxy.symm
    have he : (nxt y x e != y) = e := by rw [bne_comm]; exact bne_nxt y x e hxy.symm
    obtain ⟨l, h4, h5, h6⟩ := ih u hu h1 (nxt y x e) x hne.symm
    have hh : l ++ [nxt y x e] ++ [x, y] = l ++ [nxt y x e, x] ++ [y] := by simp
    refine ⟨l ++ [nxt y x e], ?_, by simp; omega, ?_⟩
    · rw [hh, G.legal_snoc hd]
      exact ⟨h4, hxy, by rw [h6, he]; exact h2⟩
    · rw [hh, st_snoc, h6, he, h3]

/-- The state depends on the last 47 letters only. -/
theorem Good.st_congr (G : Good A d) (P : Preds A) {w w' s : Word} (hs : 47 ≤ s.length)
    (h : s <:+ w) (h' : s <:+ w') : A.st w = A.st w' := by
  have key : ∀ {w w' : Word}, s <:+ w → s <:+ w' → A.rs (A.st w) <+: A.rs (A.st w') := by
    intro w w' h h'
    have L := G.ls_run (bits w)
    have L' := G.ls_run (bits w')
    refine L'.2.2 _ L.1 ?_
    have hlen : (A.rs (A.run 0 (bits w))).length ≤ 45 := by
      have h1 := P.depth _ L.1
      by_contra hc
      have h2 := G.rstr_prefix 46 L.1
      have h3 : ∀ (k v : ℕ), v < A.n → (A.rstr k v).length < k → A.rstr k v = A.rs v := by
        intro k
        induction k with
        | zero => intro v _ h; simp at h
        | succ k ih =>
          intro v hv h
          by_cases h0 : v = 0
          · subst h0; simp [rstr]
          · have := G.pa_lt v hv h0
            rw [G.rs_eq hv h0]
            simp only [rstr, h0, ite_false, length_cons] at h ⊢
            rw [ih _ (by omega) (by omega)]
      rw [h3 46 _ L.1 (by omega)] at h1
      exact hc h1
    have hb : (bits s).reverse <+: (bits w).reverse := by
      rw [reverse_prefix]; obtain ⟨t, rfl⟩ := h; exact bits_append_left t s
    have hb' : (bits s).reverse <+: (bits w').reverse := by
      rw [reverse_prefix]; obtain ⟨t, rfl⟩ := h'; exact bits_append_left t s
    refine (prefix_of_prefix_length_le L.2.1 hb ?_).trans hb'
    rw [length_reverse, bits_length]; omega
  have h1 := key h h'
  have h2 := key h' h
  exact G.rs_inj _ (G.st_lt _) _ (G.st_lt _) (h1.eq_of_length (le_antisymm h1.length_le h2.length_le))

end Aut
end DelicateCompute
