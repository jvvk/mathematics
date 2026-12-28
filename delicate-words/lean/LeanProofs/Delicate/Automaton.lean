/-
# The automaton that tracks short squares

`DelicateCompute.Basic` builds tables and checks them. Here the checks are shown to imply that the
automaton rejects exactly the words that contain a square of period at most `d`.
-/
import LeanProofs.Delicate.SquareFreeEst
import DelicateCompute.Numbers

namespace DelicateCompute

open Delicate.Ternary List

theorem allB_iff {f : ℕ → Bool} {n : ℕ} : allB f n = true ↔ ∀ v < n, f v = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | rfl
      exacts [h2 v h, h1]
    · exact fun h => ⟨h n (by omega), fun v hv => h v (by omega)⟩

theorem tab_getD (n : ℕ) (f : ℕ → ℕ) (i d : ℕ) : (tab n f).getD i d = if i < n then f i else d := by
  simp only [tab, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> simp_all

theorem iter_succ {α : Type} (f : α → α) (n : ℕ) (x : α) : iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter, ih, iter]

/-! ### Bits of words -/

@[simp] theorem bits_nil : bits [] = [] := rfl
@[simp] theorem bits_one (a : Letter) : bits [a] = [] := rfl
@[simp] theorem bits_two (a b : Letter) : bits [a, b] = [] := rfl
@[simp] theorem bits_cons (a b c : Letter) (l : List Letter) :
    bits (a :: b :: c :: l) = (a != c) :: bits (b :: c :: l) := rfl

theorem bits_split (l : Word) (a b : Letter) (r : Word) :
    bits (l ++ a :: b :: r) = bits (l ++ [a, b]) ++ bits (a :: b :: r) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases l with _ | ⟨y, _ | ⟨z, l⟩⟩
    · simp
    · simp
    · simpa using ih

theorem bits_reverse : ∀ w : Word, bits w.reverse = (bits w).reverse
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    have h := bits_reverse (b :: c :: l)
    have := bits_split l.reverse c b [a]
    simp only [reverse_cons, append_assoc, cons_append, nil_append] at h this ⊢
    rw [this, h]
    simp [bne_comm]

theorem bits_length : ∀ w : Word, (bits w).length = w.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    have h := bits_length (b :: c :: l)
    simp only [bits_cons, length_cons] at h ⊢
    omega

theorem bits_append_right (x r : Word) : bits x <+: bits (x ++ r) := by
  rcases x.eq_nil_or_concat with rfl | ⟨x, b, rfl⟩
  · simp
  rcases x.eq_nil_or_concat with rfl | ⟨x, a, rfl⟩
  · simp
  · have := bits_split x a b r
    simp only [concat_eq_append, append_assoc, cons_append, nil_append] at this ⊢
    rw [this]
    exact prefix_append _ _

theorem bits_append_left (l x : Word) : bits x <:+ bits (l ++ x) := by
  have := bits_append_right x.reverse l.reverse
  rw [← reverse_append, bits_reverse, bits_reverse, reverse_prefix] at this
  exact this

theorem bits_infix {x w : Word} (h : x <:+: w) : bits x <:+: bits w := by
  obtain ⟨l, r, rfl⟩ := h
  exact (bits_append_left l x).isInfix.trans (bits_append_right _ r).isInfix

theorem bits_tail (w : Word) : bits w.tail = (bits w).tail := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp

theorem bits_drop (k : ℕ) (w : Word) : bits (w.drop k) = (bits w).drop k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [← drop_tail, ih, bits_tail, drop_tail]

theorem bits_take : ∀ (w : Word) (k : ℕ), bits (w.take (k + 2)) = (bits w).take k
  | [], _ => by simp
  | [_], _ => by simp
  | [_, _], _ => by simp
  | a :: b :: c :: l, 0 => by simp
  | a :: b :: c :: l, k + 1 => by
    have := bits_take (b :: c :: l) k
    simpa using this

/-- No two neighbours are equal. -/
abbrev Adj (w : Word) : Prop := w.IsChain (· ≠ ·)

theorem nxt_bne : ∀ a b c : Letter, a ≠ b → b ≠ c → nxt a b (a != c) = c := by decide
theorem bne_nxt : ∀ (a b : Letter) (e : Bool), a ≠ b → (a != nxt a b e) = e := by decide
theorem ne_nxt : ∀ (a b : Letter) (e : Bool), a ≠ b → b ≠ nxt a b e := by decide

theorem dec_eq (a b : Letter) (β : List Bool) : ∃ l, dec a b β = a :: b :: l := by
  induction β generalizing a b with
  | nil => exact ⟨[], rfl⟩
  | cons e β ih => obtain ⟨l, h⟩ := ih b (nxt a b e); exact ⟨_, by rw [dec, h]⟩

theorem dec_bits : ∀ (a b : Letter) (l : Word), Adj (a :: b :: l) → dec a b (bits (a :: b :: l)) = a :: b :: l
  | _, _, [], _ => rfl
  | a, b, c :: l, h => by
    have h2 := isChain_cons_cons.1 h
    have h3 := isChain_cons_cons.1 h2.2
    rw [bits_cons, dec, nxt_bne a b c h2.1 h3.1, dec_bits b c l h2.2]

theorem adj_dec (a b : Letter) (β : List Bool) (h : a ≠ b) : Adj (dec a b β) := by
  induction β generalizing a b with
  | nil => simpa [dec] using h
  | cons e β ih =>
    have := ih b (nxt a b e) (ne_nxt a b e h)
    obtain ⟨l, hl⟩ := dec_eq b (nxt a b e) β
    rw [hl] at this
    rw [dec, hl]
    exact isChain_cons_cons.2 ⟨h, this⟩

theorem bits_dec (a b : Letter) (β : List Bool) (h : a ≠ b) : bits (dec a b β) = β := by
  induction β generalizing a b with
  | nil => rfl
  | cons e β ih =>
    have := ih b (nxt a b e) (ne_nxt a b e h)
    obtain ⟨l, hl⟩ := dec_eq b (nxt a b e) β
    rw [hl] at this
    rw [dec, hl, bits_cons, this, bne_nxt a b e h]

theorem nxt_perm : ∀ (σ : Equiv.Perm (Fin 3)) (a b : Letter) (e : Bool), a ≠ b →
    nxt (σ a) (σ b) e = σ (nxt a b e) := by decide

theorem dec_map (σ : Equiv.Perm (Fin 3)) (a b : Letter) (β : List Bool) (h : a ≠ b) :
    dec (σ a) (σ b) β = (dec a b β).map σ := by
  induction β generalizing a b with
  | nil => rfl
  | cons e β ih => rw [dec, dec, nxt_perm σ a b e h, ih _ _ (ne_nxt a b e h), map_cons]

theorem exists_perm : ∀ a b : Letter, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by decide

theorem bne_perm : ∀ (σ : Equiv.Perm (Fin 3)) (a b : Letter), (σ a != σ b) = (a != b) := by decide

theorem bits_map (σ : Equiv.Perm (Fin 3)) : ∀ w : Word, bits (w.map σ) = bits w
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: l => by
    have h := bits_map σ (b :: c :: l)
    rw [map_cons, map_cons, map_cons] at *
    rw [bits_cons, bits_cons, ← h]
    rw [bne_perm]

theorem minSq_map {u : Word} (h : MinSq u) (σ : Equiv.Perm (Fin 3)) : MinSq (u.map σ) := by
  refine ⟨by simpa using h.1, fun v hv hl hs => ?_⟩
  refine h.2 (v.map σ.symm) (by simpa using hv) (by simpa using hl) ?_
  have := hs.map σ.symm
  simpa [Function.comp_def] using this

theorem legal_adj {d : ℕ} (hd : 1 ≤ d) {w : Word} (h : Legal d w) : Adj w := by
  rw [Adj, isChain_iff_forall_rel_of_append_cons_cons]
  rintro a b l r rfl rfl
  exact h [a] (by simp) (by simpa using hd) ⟨l, r, by simp⟩

/-! ### Searching for squares -/

theorem pre_spec : ∀ (p : ℕ) (l r : Word), pre p l r = true → ∃ s, r = l.take p ++ s ∧ p ≤ l.length
  | 0, l, r, _ => ⟨r, by simp, by simp⟩
  | p + 1, [], r, h => by simp [pre] at h
  | p + 1, a :: l, [], h => by simp [pre] at h
  | p + 1, a :: l, b :: r, h => by
    simp only [pre, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨s, hs, hl⟩ := pre_spec p l r h.2
    exact ⟨s, by simp [h.1, hs], by simpa using hl⟩

theorem front_spec (w : Word) : ∀ (k p : ℕ), front k p w (w.drop p) = true →
    ∃ q, p ≤ q ∧ q < p + k ∧ q ≤ w.length ∧ w.take q ++ w.take q <+: w
  | 0, p, h => by simp [front] at h
  | k + 1, p, h => by
    rw [front.eq_def, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨s, hs, hl⟩ := pre_spec _ _ _ h
      refine ⟨p, le_rfl, by omega, hl, s, ?_⟩
      rw [append_assoc, ← hs, take_append_drop]
    · cases hd : w.drop p with
      | nil => simp [hd] at h
      | cons a r =>
        have : r = w.drop (p + 1) := by rw [← tail_drop, hd, tail_cons]
        rw [hd] at h
        simp only [this] at h
        obtain ⟨q, h1, h2, h3⟩ := front_spec w k (p + 1) h
        exact ⟨q, by omega, by omega, h3⟩

theorem endsSq_spec {k : ℕ} {w : Word} (h : endsSq k w = true) :
    ∃ v : Word, v ≠ [] ∧ v.length ≤ k ∧ v ++ v <:+ w.reverse := by
  rw [endsSq, ← drop_one] at h
  obtain ⟨q, h1, h2, h3, h4⟩ := front_spec w k 1 h
  refine ⟨(w.take q).reverse, ?_, by simp only [length_reverse, length_take]; omega, ?_⟩
  · intro h; have := congrArg length h; simp only [length_reverse, length_take, length_nil] at this; omega
  · rw [← reverse_append]; exact reverse_suffix.2 h4

theorem appendOk_of (k : ℕ) : ∀ (u w : Word),
    (∀ s, s ≠ [] → s <+: u → endsSq k (s.reverse ++ w) = false) → appendOk k w u = true
  | [], _, _ => rfl
  | c :: u, w, h => by
    rw [appendOk, Bool.and_eq_true]
    refine ⟨by simpa using h [c] (by simp) ⟨u, rfl⟩, appendOk_of k u _ fun s _ hs => ?_⟩
    simpa using h (c :: s) (by simp) ((prefix_cons_inj c).2 hs)

theorem minB_of {u : Word} (h : MinSq u) : minB u.length u.reverse = true := by
  have hu : 0 < u.length := length_pos_iff.2 h.1
  refine appendOk_of _ _ _ fun s _ hs => ?_
  rw [reverse_reverse] at hs
  by_contra hc
  obtain ⟨v, h1, h2, h3⟩ := endsSq_spec (by simpa using hc)
  refine h.2 v h1 (by omega) (h3.isInfix.trans ?_)
  rw [reverse_append, reverse_reverse, reverse_reverse]
  obtain ⟨t, rfl⟩ := hs
  exact ⟨[], t, by simp⟩

theorem minSq_squareFree {u : Word} (h : MinSq u) : SquareFree u := by
  intro v hv hs
  have h1 := hs.length_le
  have h2 : 0 < v.length := length_pos_iff.2 hv
  rw [length_append] at h1
  exact h.2 v hv (by omega) (hs.trans ⟨[], u, by simp⟩)

theorem squareFree_adj {u : Word} (h : SquareFree u) : Adj u := legal_adj (d := 1) le_rfl (h.legal 1)

theorem dfs_spec {chk : ℕ → List Letter → Bool} : ∀ (k p : ℕ) (rw : Word), dfs chk k p rw = true →
    ∀ s : Word, s.length ≤ k → SquareFree (s ++ rw).reverse → chk (p + s.length) (s ++ rw) = true
  | 0, p, rw, h, s, hs, _ => by
    obtain rfl : s = [] := by simpa using hs
    simpa [dfs] using h
  | k + 1, p, rw, h, s, hs, hf => by
    simp only [dfs, Bool.and_eq_true] at h
    rcases s.eq_nil_or_concat with rfl | ⟨s, c, rfl⟩
    · simpa using h.1
    · have hc := all_eq_true.1 h.2 c (by fin_cases c <;> simp)
      simp only [concat_eq_append, append_assoc, singleton_append, length_append, length_singleton]
        at hs hf ⊢
      rw [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · obtain ⟨v, h1, _, h3⟩ := endsSq_spec hc
        refine absurd (h3.isInfix.trans ?_) (hf v h1)
        rw [reverse_append]
        exact ⟨[], s.reverse, by simp⟩
      · have := dfs_spec k (p + 1) (c :: rw) hc s (by omega) hf
        rwa [show p + (s.length + 1) = p + 1 + s.length by omega]

/-- A check that passes the search holds, after renaming letters, for every minimal square. -/
theorem dfs_minSq {chk : ℕ → List Letter → Bool} {d : ℕ} (h : dfs chk (d - 2) 2 [1, 0] = true)
    {u : Word} (hu : MinSq u) (h2 : 2 ≤ u.length) (hd : u.length ≤ d) :
    ∃ σ : Equiv.Perm (Fin 3), chk u.length (u.map σ).reverse = true := by
  obtain ⟨a, b, l, rfl⟩ : ∃ a b l, u = a :: b :: l := by
    rcases u with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all
  obtain ⟨σ, ha, hb⟩ := exists_perm a b (isChain_cons_cons.1 (squareFree_adj (minSq_squareFree hu))).1
  refine ⟨σ.symm, ?_⟩
  have hm := minSq_squareFree (minSq_map hu σ.symm)
  have e : (a :: b :: l).map σ.symm = 0 :: 1 :: l.map σ.symm := by simp [← ha, ← hb]
  rw [e] at hm ⊢
  have := dfs_spec _ _ _ h (l.map σ.symm).reverse (by simp at hd ⊢; omega) (by simpa using hm)
  have e2 : (a :: b :: l).length = 2 + (l.map σ.symm).reverse.length := by simp; omega
  rw [e2]
  simpa using this

/-! ### The automaton -/

namespace Aut
variable {A : Aut} {d : ℕ}

/-- The checks on nodes and transitions, as statements. -/
structure Tree (A : Aut) : Prop where
  pos : 0 < A.n
  pa_lt : ∀ v < A.n, v ≠ 0 → A.pa v < v
  fa_lt : ∀ v < A.n, v ≠ 0 → A.fa v < v
  go_pa : ∀ v < A.n, v ≠ 0 → A.go (A.pa v) (A.la v) = v
  fa_eq : ∀ v < A.n, v ≠ 0 → A.fa v = if A.pa v = 0 then 0 else A.go (A.fa (A.pa v)) (A.la v)
  go_lt : ∀ v < A.n, ∀ e, A.go v e < A.n
  go_eq : ∀ v < A.n, ∀ e, A.isChild v e = true ∨ A.go v e = if v = 0 then 0 else A.go (A.fa v) e
  rej_eq : ∀ v < A.n, ∀ e, A.rej v e = (A.own v e || (v != 0 && A.rej (A.fa v) e))

/-- The automaton tracks the squares of period from 2 to `d`. -/
structure Good (A : Aut) (d : ℕ) : Prop extends Tree A where
  own_ok : ∀ v < A.n, ∀ e, A.own v e = true → isPat d ((e :: A.rstr (2 * d) v).reverse) = true
  complete : dfs A.rootOk (d - 2) 2 [1, 0] = true

theorem tree_of (h0 : 0 < A.n) (h1 : ∀ v < A.n, A.nodeOk v = true)
    (he : ∀ v < A.n, ∀ e, A.edgeOk v e = true) : Tree A := by
  have hn : ∀ v < A.n, v ≠ 0 → A.pa v < v ∧ A.fa v < v ∧ A.go (A.pa v) (A.la v) = v ∧
      A.fa v = if A.pa v = 0 then 0 else A.go (A.fa (A.pa v)) (A.la v) := by
    intro v hv h0
    simpa [nodeOk, h0, and_assoc] using h1 v hv
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at he
  exact ⟨h0, fun v hv h => (hn v hv h).1, fun v hv h => (hn v hv h).2.1,
    fun v hv h => (hn v hv h).2.2.1, fun v hv h => (hn v hv h).2.2.2,
    fun v hv e => (he v hv e).1.1, fun v hv e => (he v hv e).1.2, fun v hv e => (he v hv e).2⟩

theorem good_of_ok (h : A.ok d = true) : Good A d := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, allB_iff] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have ho : ∀ v < A.n, ∀ e, A.ownOk d v e = true := by
    intro v hv e; cases e
    exacts [(h1 v hv).1.2, (h1 v hv).2]
  refine ⟨tree_of h0 (fun v hv => (h1 v hv).1.1.1.1) ?_,
    fun v hv e h => by simpa [ownOk, h] using ho v hv e, h2⟩
  intro v hv e; cases e
  exacts [(h1 v hv).1.1.1.2, (h1 v hv).1.1.2]

/-- The string of a node, latest bit first. -/
def rs (A : Aut) (v : ℕ) : List Bool := A.rstr v v

theorem Tree.rstr_eq (G : Tree A) : ∀ (k v : ℕ), v < A.n → v ≤ k → A.rstr k v = A.rs v := by
  have key : ∀ (k l v : ℕ), v < A.n → v ≤ k → v ≤ l → A.rstr k v = A.rstr l v := by
    intro k
    induction k with
    | zero =>
      intro l v _ h _
      obtain rfl : v = 0 := by omega
      cases l <;> simp [rstr]
    | succ k ih =>
      intro l v hv h1 h2
      by_cases h0 : v = 0
      · subst h0; cases l <;> simp [rstr]
      · have := G.pa_lt v hv h0
        obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        simp only [rstr, h0, ite_false]
        rw [ih l _ (by omega) (by omega) (by omega)]
  exact fun k v hv hk => key k v v hv hk le_rfl

@[simp] theorem rs_zero : A.rs 0 = [] := rfl

theorem Tree.rs_eq (G : Tree A) {v : ℕ} (hv : v < A.n) (h0 : v ≠ 0) :
    A.rs v = A.la v :: A.rs (A.pa v) := by
  have := G.pa_lt v hv h0
  obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
  rw [rs, rstr, ite_eq_right h0, G.rstr_eq m _ (by omega) (by omega)]

theorem rstr_prefix (A : Aut) : ∀ (k l v : ℕ), k ≤ l → A.rstr k v <+: A.rstr l v
  | 0, _, _, _ => by simp [rstr]
  | k + 1, 0, _, h => by omega
  | k + 1, l + 1, v, h => by
    by_cases h0 : v = 0
    · simp [rstr, h0]
    · simp only [rstr, h0, ite_false]
      exact (prefix_cons_inj _).2 (rstr_prefix A k l _ (by omega))

theorem Tree.rstr_prefix (G : Tree A) (k : ℕ) {v : ℕ} (hv : v < A.n) : A.rstr k v <+: A.rs v := by
  rw [← G.rstr_eq (max k v) v hv (le_max_right _ _)]
  exact Aut.rstr_prefix A _ _ _ (le_max_left _ _)

theorem Tree.rs_inj (G : Tree A) : ∀ v < A.n, ∀ w < A.n, A.rs v = A.rs w → v = w := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv w hw h
    by_cases h0 : v = 0
    · subst h0
      by_contra hc
      rw [G.rs_eq hw (Ne.symm hc)] at h
      simp at h
    · by_cases hw0 : w = 0
      · subst hw0; rw [G.rs_eq hv h0] at h; simp at h
      · rw [G.rs_eq hv h0, G.rs_eq hw hw0, cons.injEq] at h
        have h1 := G.pa_lt v hv h0
        have h2 := G.pa_lt w hw hw0
        have := ih _ h1 (by omega) _ (by omega) h.2
        rw [← G.go_pa v hv h0, ← G.go_pa w hw hw0, this, h.1]

/-- `v` carries the longest string of the tree that ends the history `γ` (latest bit first). -/
def LS (A : Aut) (γ : List Bool) (v : ℕ) : Prop :=
  v < A.n ∧ A.rs v <+: γ ∧ ∀ m < A.n, A.rs m <+: γ → A.rs m <+: A.rs v

theorem Tree.child (G : Tree A) {v : ℕ} (hv : v < A.n) {e : Bool} (h : A.isChild v e = true) :
    A.rs (A.go v e) = e :: A.rs v := by
  simp only [isChild, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rw [G.rs_eq (G.go_lt v hv e) h.1.1, h.1.2, h.2]

/-- A string of the tree that ends `e :: γ` is empty or extends one that ends `γ`. -/
theorem Tree.split (G : Tree A) {m : ℕ} (hm : m < A.n) {e : Bool} {γ : List Bool}
    (h : A.rs m <+: e :: γ) :
    m = 0 ∨ A.pa m < A.n ∧ A.rs m = e :: A.rs (A.pa m) ∧ A.rs (A.pa m) <+: γ ∧
      A.go (A.pa m) e = m ∧ A.isChild (A.pa m) e = true := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  · rw [G.rs_eq hm h0] at h ⊢
    obtain ⟨h1, h2⟩ := cons_prefix_cons.1 h
    have h3 := G.pa_lt m hm h0
    have h4 := G.go_pa m hm h0
    rw [h1] at h4
    exact Or.inr ⟨by omega, by rw [h1], h2, h4, by simp [isChild, h4, h0, h1]⟩

theorem prefix_dropLast {α : Type*} {l L : List α} (h : l <+: L) (hne : l ≠ L) : l <+: L.dropLast := by
  rcases L.eq_nil_or_concat with rfl | ⟨L, a, rfl⟩
  · simpa using h
  · rw [concat_eq_append, dropLast_concat] at *
    exact (prefix_concat_iff.1 h).resolve_left hne

theorem Tree.main (G : Tree A) : ∀ v < A.n, (v ≠ 0 → A.LS (A.rs v).dropLast (A.fa v)) ∧
    ∀ γ e, A.LS γ v → A.LS (e :: γ) (A.go v e) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    have hf : v ≠ 0 → A.LS (A.rs v).dropLast (A.fa v) := by
      intro h0
      have h1 := G.pa_lt v hv h0
      rw [G.fa_eq v hv h0, G.rs_eq hv h0]
      by_cases hp : A.pa v = 0
      · rw [ite_eq_left hp, hp]
        exact ⟨G.pos, by simp, fun m _ h => by simpa using h⟩
      · rw [ite_eq_right hp]
        have hpn : A.pa v < A.n := by omega
        have h2 := (ih _ h1 hpn).1 hp
        have h3 := G.fa_lt _ hpn hp
        have := (ih _ (h3.trans h1) h2.1).2 _ (A.la v) h2
        rwa [dropLast_cons_of_ne_nil (by rw [G.rs_eq hpn hp]; simp)]
    refine ⟨hf, fun γ e h => ?_⟩
    by_cases hc : A.isChild v e = true
    · refine ⟨G.go_lt v hv e, ?_, fun m hm hp => ?_⟩
      · rw [G.child hv hc]; exact (prefix_cons_inj e).2 h.2.1
      · rcases G.split hm hp with rfl | ⟨h1, h2, h3, -, -⟩
        · simp
        · rw [G.child hv hc, h2]; exact (prefix_cons_inj e).2 (h.2.2 _ h1 h3)
    · rw [(G.go_eq v hv e).resolve_left hc]
      have key : ∀ m < A.n, m ≠ 0 → A.rs m <+: e :: γ → A.rs m <+: e :: (A.rs v).dropLast := by
        intro m hm h0 hp
        obtain ⟨h1, h2, h3, h4, h5⟩ := (G.split hm hp).resolve_left h0
        rw [h2]
        refine (prefix_cons_inj e).2 (prefix_dropLast (h.2.2 _ h1 h3) fun he => hc ?_)
        rwa [G.rs_inj _ h1 _ hv he] at h5
      by_cases h0 : v = 0
      · rw [ite_eq_left h0]
        refine ⟨G.pos, by simp, fun m hm hp => ?_⟩
        by_cases hm0 : m = 0
        · simp [hm0]
        · exfalso
          obtain ⟨h1, h2, h3, h4, h5⟩ := (G.split hm hp).resolve_left hm0
          have := h.2.2 _ h1 h3
          rw [h0] at this hc
          rw [G.rs_inj _ h1 _ G.pos (by simpa using this)] at h5
          exact hc h5
      · rw [ite_eq_right h0]
        have h2 := hf h0
        have h3 := (ih _ (G.fa_lt v hv h0) h2.1).2 _ e h2
        refine ⟨h3.1, h3.2.1.trans ((prefix_cons_inj e).2 ((dropLast_prefix _).trans h.2.1)), ?_⟩
        intro m hm hp
        by_cases hm0 : m = 0
        · simp [hm0]
        · exact h3.2.2 m hm (key m hm hm0 hp)

theorem run_append (v : ℕ) (β γ : List Bool) : A.run v (β ++ γ) = A.run (A.run v β) γ := foldl_append

theorem Tree.ls_run (G : Tree A) (β : List Bool) : A.LS β.reverse (A.run 0 β) := by
  induction β using reverseRecOn with
  | nil => exact ⟨G.pos, by simp [run], fun m _ h => by simpa [run] using h⟩
  | append_singleton β e ih =>
    rw [run_append, reverse_concat]
    exact (G.main _ ih.1).2 _ e ih

theorem Tree.rej_iff (G : Tree A) : ∀ v < A.n, ∀ e, A.rej v e = true ↔
    ∃ m < A.n, A.rs m <+: A.rs v ∧ A.own m e = true := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv e
    rw [G.rej_eq v hv e, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact ⟨v, hv, prefix_rfl, h⟩
      · simp only [Bool.and_eq_true, bne_iff_ne] at h
        have h2 := (G.main v hv).1 h.1
        obtain ⟨m, h3, h4, h5⟩ := (ih _ (G.fa_lt v hv h.1) h2.1 e).1 h.2
        exact ⟨m, h3, h4.trans (h2.2.1.trans (dropLast_prefix _)), h5⟩
    · rintro ⟨m, h1, h2, h3⟩
      by_cases he : m = v
      · exact Or.inl (he ▸ h3)
      · have h0 : v ≠ 0 := by
          rintro rfl
          exact he (G.rs_inj _ h1 _ G.pos (by simpa using h2))
        have h4 := (G.main v hv).1 h0
        refine Or.inr ?_
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨h0, (ih _ (G.fa_lt v hv h0) h4.1 e).2 ⟨m, h1, h4.2.2 m h1
          (prefix_dropLast h2 fun hh => he (G.rs_inj _ h1 _ hv hh)), h3⟩⟩

theorem acc_append (v : ℕ) (β γ : List Bool) :
    A.acc v (β ++ γ) = (A.acc v β && A.acc (A.run v β) γ) := by
  induction β generalizing v with
  | nil => simp [acc, run]
  | cons e β ih => simp [acc, ih, run, Bool.and_assoc]

theorem acc_iff (β : List Bool) : ∀ v, A.acc v β = true ↔
    ∀ β₁ e β₂, β = β₁ ++ e :: β₂ → A.rej (A.run v β₁) e = false := by
  induction β with
  | nil => intro v; simp [acc]
  | cons f β ih =>
    intro v
    simp only [acc, Bool.and_eq_true, ih, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩ (_ | ⟨g, β₁⟩) e β₂ h
      · simp only [nil_append, cons.injEq] at h; rw [← h.1]; exact h1
      · simp only [cons_append, cons.injEq] at h
        rw [← h.1]; exact h2 β₁ e β₂ h.2
    · exact fun h => ⟨h [] f β rfl, fun β₁ e β₂ hh => h (f :: β₁) e β₂ (by rw [hh]; rfl)⟩

theorem Tree.walkOwn_spec (G : Tree A) : ∀ (β : List Bool) (v : ℕ), v < A.n →
    A.walkOwn v β = true → ∃ m < A.n, ∃ β' e, β = β' ++ [e] ∧ A.rs m = β'.reverse ++ A.rs v ∧
      A.own m e = true
  | [], v, _, h => by simp [walkOwn] at h
  | [e], v, hv, h => ⟨v, hv, [], e, rfl, by simp, by simpa [walkOwn] using h⟩
  | e :: f :: β, v, hv, h => by
    simp only [walkOwn, Bool.and_eq_true] at h
    obtain ⟨m, h1, β', g, h2, h3, h4⟩ := G.walkOwn_spec (f :: β) _ (G.go_lt v hv e) h.2
    refine ⟨m, h1, e :: β', g, by rw [h2]; rfl, ?_, h4⟩
    rw [h3, G.child hv h.1]
    simp

/-- A pattern inside the bits of a word gives a square in the word. -/
theorem square_of_pat {w : Word} (hw : Adj w) {π : List Bool} (h : isPat d π = true)
    (hs : π <:+: bits w) : ¬ Legal d w := by
  obtain ⟨β₁, β₂, hb⟩ := hs
  simp only [isPat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  set x := (w.drop β₁.length).take (π.length + 2) with hx
  have hxw : x <:+: w := (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
  have hxb : bits x = π := by
    rw [hx, bits_take, bits_drop, ← hb, append_assoc, drop_left, take_left]
  have hl : 2 ≤ x.length := by
    have := bits_length w
    have hh := congrArg length hb
    simp only [length_append] at hh
    have hd : 0 < (dec 0 1 π).length := by omega
    by_cases hπ : π = []
    · subst hπ; simp [dec] at h1
    · have : 0 < π.length := length_pos_iff.2 hπ
      rw [hx, length_take, length_drop]; omega
  obtain ⟨a, b, l, hab⟩ : ∃ a b l, x = a :: b :: l := by
    rcases hxe : x with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [hxe] at hl; simp at hl
    · rw [hxe] at hl; simp at hl
    · exact ⟨a, b, l, rfl⟩
  have hxa : Adj x := hw.infix hxw
  rw [hab] at hxa hxb
  have hne := (isChain_cons_cons.1 hxa).1
  obtain ⟨σ, rfl, rfl⟩ := exists_perm a b hne
  have h4 := dec_bits _ _ _ hxa
  rw [hxb, dec_map σ 0 1 _ (by decide)] at h4
  intro hL
  set p := (dec 0 1 π).length / 2
  refine hL ((dec 0 1 π).take p |>.map σ) ?_ (by simp; omega) (IsInfix.trans ?_ hxw)
  · intro hn
    have := congrArg length hn
    simp only [length_map, length_take, length_nil] at this
    omega
  · rw [hab, ← h4, ← map_append]
    have h5 : (dec 0 1 π).take p ++ (dec 0 1 π).take p = dec 0 1 π := by
      nth_rewrite 2 [h3]; exact take_append_drop _ _
    rw [h5]

/-- **The automaton rejects exactly the words with a square of period at most `d`.** -/
theorem Good.legal_iff (G : Good A d) (hd : 1 ≤ d) {w : Word} :
    Legal d w ↔ Adj w ∧ A.acc 0 (bits w) = true := by
  constructor
  · intro h
    refine ⟨legal_adj hd h, (acc_iff _ _).2 fun β₁ e β₂ hb => ?_⟩
    by_contra hc
    have hL := G.ls_run β₁
    obtain ⟨m, h1, h2, h3⟩ := (G.rej_iff _ hL.1 e).1 (by simpa using hc)
    refine square_of_pat (legal_adj hd h) (G.own_ok m h1 e h3) ?_ h
    have h4 := (prefix_cons_inj e).2 (((G.rstr_prefix (2 * d) h1).trans h2).trans hL.2.1)
    have h5 := reverse_suffix.2 h4
    rw [hb]
    refine h5.isInfix.trans ⟨[], β₂, by simp⟩
  · rintro ⟨hA, h⟩ u
    induction hn : u.length using Nat.strong_induction_on generalizing u with
    | _ n ih =>
      intro hu hud hs
      have hm : MinSq u := ⟨hu, fun v hv hl hvs => ih _ (hn ▸ hl) v rfl hv (by omega) (hvs.trans hs)⟩
      have h2 : 2 ≤ u.length := by
        rcases u with _ | ⟨a, _ | ⟨b, l⟩⟩
        · exact absurd rfl hu
        · have := hA.infix hs
          simp at this
        · simp
      obtain ⟨σ, hσ⟩ := dfs_minSq G.complete hm h2 (hn ▸ hud)
      have hmb := minB_of (minSq_map hm σ)
      rw [length_map] at hmb
      simp only [rootOk, hmb, Bool.not_true, Bool.or_false, reverse_reverse] at hσ
      rw [← map_append, bits_map] at hσ
      obtain ⟨m, h3, β', e, h4, h5, h6⟩ := G.walkOwn_spec _ _ G.pos hσ
      obtain ⟨β₁, β₂, hb⟩ := bits_infix hs
      rw [h4] at hb
      have := (acc_iff _ _).1 h (β₁ ++ β') e β₂ (by rw [← hb]; simp)
      have hL := G.ls_run (β₁ ++ β')
      rw [(G.rej_iff _ hL.1 e).2 ⟨m, h3, hL.2.2 m h3 (by rw [h5]; simp), h6⟩] at this
      exact absurd this (by simp)

end Aut
end DelicateCompute
