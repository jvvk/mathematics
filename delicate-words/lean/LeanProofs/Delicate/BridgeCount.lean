/-
# Counting bridges

The number of words of length `j` that join a word `w` to a reversed word `z.reverse` without a square of
period up to 24 is an entry of the tables checked in `Cert.Bridges0` to `Cert.Bridges3`.
-/
import LeanProofs.Delicate.Weights

namespace DelicateCompute

open Delicate.Ternary List

/-! ### Numbering of pairs of letters -/

/-- The renaming that takes `x, y` to `0, 1`. -/
def rel (x y a : Letter) : Letter := if a = x then 0 else if a = y then 1 else 2

/-- Number of the pair `a, b` when `x, y` is the pair to be reached. -/
def code (x y a b : Letter) : ℕ :=
  match rel x y a, rel x y b with
  | 0, 1 => 0 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => 3 | 1, 2 => 4 | 2, 1 => 5 | _, _ => 0

theorem code_step : ∀ (x y a b : Letter) (e : Bool), x ≠ y → a ≠ b →
    code x y b (nxt a b e) = sw e (code x y a b) := by decide
theorem code_lt : ∀ x y a b : Letter, code x y a b < 6 := by decide
theorem code_zero : ∀ x y a b : Letter, x ≠ y → a ≠ b → (code x y a b = 0 ↔ a = x ∧ b = y) := by decide

theorem ofFn_getD {n : ℕ} (f : Fin n → Array ℕ) {c : ℕ} (hc : c < n) :
    (Array.ofFn f).getD c #[] = f ⟨c, hc⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; simp [hc]

/-! ### Live states between two live contexts -/

theorem Aut.Good.tree_word {A : Aut} {d : ℕ} (G : A.Good d) (hd : 1 ≤ d) (P : Aut.Preds A) {v : ℕ}
    (hv : v < A.n) {x y : Letter} (hxy : x ≠ y) :
    ∃ l : Word, Legal d (l ++ [x, y]) ∧ A.st (l ++ [x, y]) = v ∧
      bits (l ++ [x, y]) = (A.rs v).reverse := by
  obtain ⟨l, hl⟩ := dec_eq y x (A.rs v)
  have h1 := adj_dec y x (A.rs v) hxy.symm
  have h2 := bits_dec y x (A.rs v) hxy.symm
  rw [hl] at h1 h2
  have h3 : bits (l.reverse ++ [x, y]) = (A.rs v).reverse := by
    rw [← h2, ← bits_reverse]; simp
  refine ⟨l.reverse, (G.legal_iff hd).2 ⟨?_, ?_⟩, ?_, h3⟩
  · have : Adj (y :: x :: l).reverse := by
      rw [Adj, isChain_reverse]
      exact h1.imp fun _ _ h => Ne.symm h
    simpa using this
  · rw [h3]; exact (G.tree_acc P v hv).2
  · rw [Aut.st, h3]; exact (G.tree_acc P v hv).1

theorem flip_iff {m : Word} {p q : Letter} {x : Word} :
    Legal 24 (x ++ [q, p] ++ m.reverse) ↔ Legal 24 (m ++ [p, q] ++ x.reverse) := by
  rw [← legal_reverse]; simp

/-- Between two contexts of positive weight all weights are positive. -/
theorem hh_mid {w m : Word} {p q : Letter} (hw : 0 < hh w) (hz : 0 < hh (m ++ [p, q])) {u₁ u₂ x : Word}
    (hx : w ++ (u₁ ++ u₂) = x ++ [q, p]) (h : Legal 24 (w ++ (u₁ ++ u₂) ++ m.reverse)) :
    0 < hh (w ++ u₁) := by
  obtain ⟨l, a, b, rfl⟩ := hh_ends hw
  obtain ⟨hw1, hw2⟩ := hh_pos.1 hw
  obtain ⟨hz1, hz2⟩ := hh_pos.1 hz
  have h24 : 1 ≤ 24 := by norm_num
  obtain ⟨m', h1, h2, h3⟩ := good24.exists_context h24 preds24 100 _ (good24.st_lt _) hz2 p q
    (ends_ne h24 hz1)
  obtain ⟨l', h4, h5, h6⟩ := good24.exists_context h24 preds24 100 _ (good24.st_lt _) hw2 a b
    (ends_ne h24 hw1)
  have h7 : Legal 24 (l ++ [a, b] ++ (u₁ ++ u₂) ++ m'.reverse) := by
    rw [hx, flip_iff] at h ⊢
    exact ((good24.replace h24 hz1 h1 h3.symm _).1).1 h
  have h8 : Legal 24 (l' ++ [a, b] ++ (u₁ ++ (u₂ ++ m'.reverse))) := by
    refine ((good24.replace h24 hw1 h4 h6.symm _).1).1 ?_
    simpa using h7
  have h9 := (hh_pos.1 (hh_live (w := l' ++ [a, b] ++ u₁) (v := u₂ ++ m'.reverse) (by simpa using h8)
    (by simp; omega) (by simp; omega))).2
  refine hh_pos.2 ⟨h.infix ⟨[], u₂ ++ m.reverse, by simp⟩, ?_⟩
  rw [(good24.replace h24 hw1 h4 h6.symm u₁).2]
  exact h9

/-! ### The tables count words -/

section
variable (m : Word) (p q : Letter)

/-- `x` ends with `q, p` and joins on to `m.reverse`. -/
def Joins (x : Word) : Prop := ∃ y, x = y ++ [q, p] ∧ Legal 24 (x ++ m.reverse)

noncomputable def table (i : ℕ) : Array (Array ℕ) :=
  iter (bridgeStep L24) i (bridge0 A24 L24 (L24.ix.getD (A24.st (m ++ [p, q])) 0))

theorem table_out (i c : ℕ) (hc : c < 6) : ((table m p q i).getD c #[]).getD L24.M 0 = 0 := by
  cases i with
  | zero => rw [table, iter, bridge0]; simp only [ofFn_getD _ hc, tab_getD, lt_irrefl, ite_false]
  | succ i => rw [table, iter_succ, bridgeStep]; simp only [ofFn_getD _ hc, tab_getD, lt_irrefl, ite_false]

theorem table_step (i c k : ℕ) (hc : c < 6) (hk : k < L24.M) :
    ((table m p q (i + 1)).getD c #[]).getD k 0 =
      ((table m p q i).getD (sw false c) #[]).getD (L24.nx false k) 0 +
      ((table m p q i).getD (sw true c) #[]).getD (L24.nx true k) 0 := by
  rw [table, iter_succ, bridgeStep]
  simp only [ofFn_getD _ hc, tab_getD, hk, ite_true]
  rfl

variable {m p q}

theorem joins_base (hz : 0 < hh (m ++ [p, q])) {l : Word} {a b : Letter} (hw : 0 < hh (l ++ [a, b])) :
    Joins m p q (l ++ [a, b]) ↔ (a = q ∧ b = p) ∧
      A24.acc (A24.st (l ++ [a, b])) (A24.rs (A24.st (m ++ [p, q]))) = true := by
  have h24 : 1 ≤ 24 := by norm_num
  obtain ⟨hw1, hw2⟩ := hh_pos.1 hw
  obtain ⟨hz1, hz2⟩ := hh_pos.1 hz
  have key : (∃ y, l ++ [a, b] = y ++ [q, p]) ↔ a = q ∧ b = p := by
    constructor
    · rintro ⟨y, hy⟩
      have := (append_inj' hy rfl).2
      simpa using this
    · rintro ⟨rfl, rfl⟩; exact ⟨l, rfl⟩
  rw [Joins, exists_and_right, key]
  refine and_congr_right ?_
  rintro ⟨rfl, rfl⟩
  obtain ⟨m', h1, h2, h3⟩ := good24.tree_word h24 preds24 (good24.st_lt (m ++ [b, a]))
    (ends_ne h24 hz1)
  rw [flip_iff, (good24.replace h24 hz1 h1 h2.symm _).1, ← flip_iff, good24.legal_append h24]
  have h4 : bits (a :: b :: m'.reverse) = A24.rs (A24.st (m ++ [b, a])) := by
    have := bits_reverse (m' ++ [b, a])
    rw [h3] at this
    simpa using this
  rw [h4]
  have h5 : Adj (a :: b :: m'.reverse) := by
    have := legal_adj h24 h1.reverse
    simpa using this
  tauto

open Classical in
theorem count_eq (hz : 0 < hh (m ++ [p, q])) (i : ℕ) : ∀ (l : Word) (a b : Letter),
    0 < hh (l ++ [a, b]) →
    ∑ v ∈ words i, (if Joins m p q (l ++ [a, b] ++ v) then 1 else 0) =
      ((table m p q i).getD (code q p a b) #[]).getD (L24.ix.getD (A24.st (l ++ [a, b])) 0) 0 := by
  have h24 : 1 ≤ 24 := by norm_num
  have hpq := ends_ne h24 (hh_pos.1 hz).1
  induction i with
  | zero =>
    intro l a b hw
    obtain ⟨hw1, hw2⟩ := hh_pos.1 hw
    obtain ⟨hz1, hz2⟩ := hh_pos.1 hz
    have hk := numbered24.ix_lt _ (good24.st_lt _) hw2
    have hab := ends_ne h24 hw1
    simp only [words, Finset.sum_singleton, append_nil, joins_base hz hw]
    rw [table, iter, bridge0]
    simp only [ofFn_getD _ (code_lt _ _ _ _), tab_getD, hk, ite_true, code_zero q p a b hpq.symm hab,
      numbered24.lv_ix _ (good24.st_lt _) hw2, numbered24.lv_ix _ (good24.st_lt _) hz2,
      good24.rstr_eq _ _ (good24.st_lt _) (good24.st_lt _).le, Bool.and_eq_true, decide_eq_true_eq]
  | succ i ih =>
    intro l a b hw
    obtain ⟨hw1, hw2⟩ := hh_pos.1 hw
    have hk := numbered24.ix_lt _ (good24.st_lt _) hw2
    have hab := ends_ne h24 hw1
    rw [sum_words_succ', table_step _ _ _ _ _ _ (code_lt _ _ _ _) hk,
      ← sum_letters a b hab fun e => ((table m p q i).getD (sw e (code q p a b)) #[]).getD
        (L24.nx e (L24.ix.getD (A24.st (l ++ [a, b])) 0)) 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e1 : ∀ v, l ++ [a, b] ++ c :: v = l ++ [a] ++ [b, c] ++ v := by simp
    have e2 : l ++ [a] ++ [b, c] = l ++ [a, b] ++ [c] := by simp
    by_cases hc : 0 < hh (l ++ [a, b] ++ [c])
    · obtain ⟨h1, h2⟩ := hh_pos.1 hc
      obtain ⟨-, hbc, hr⟩ := (good24.legal_snoc h24).1 h1
      rw [Aut.st_snoc] at h2
      simp only [e1]
      rw [ih _ b c (by rw [e2]; exact hc), ite_eq_left hbc, numbered24.nx_eq _ hk,
        numbered24.lv_ix _ (good24.st_lt _) hw2, ite_eq_left ⟨hr, h2⟩, e2, Aut.st_snoc,
        ← code_step q p a b _ hpq.symm hab, nxt_bne a b c hab hbc]
    · rw [Finset.sum_eq_zero]
      · split
        case isFalse => rfl
        case isTrue hbc =>
          rw [numbered24.nx_eq _ hk, numbered24.lv_ix _ (good24.st_lt _) hw2, ite_eq_right, table_out]
          · rw [← code_step q p a b _ hpq.symm hab]; exact code_lt _ _ _ _
          · rintro ⟨h1, h2⟩
            exact hc (hh_pos.2 ⟨(good24.legal_snoc h24).2 ⟨hw1, hbc, h1⟩, by rw [Aut.st_snoc]; exact h2⟩)
      · intro v _
        rw [ite_eq_right]
        rintro ⟨y, h1, h2⟩
        exact hc (hh_mid (u₁ := [c]) (u₂ := v) hw hz h1 h2)

open Classical in
theorem card_bridges_eq (hz : 0 < hh (m ++ [p, q])) {l : Word} {a b : Letter} (hw : 0 < hh (l ++ [a, b]))
    (j : ℕ) : (bridges (l ++ [a, b]) (m ++ [p, q]) j).card =
      ((table m p q (j + 2)).getD (code q p a b) #[]).getD (L24.ix.getD (A24.st (l ++ [a, b])) 0) 0 := by
  rw [← count_eq hz _ _ _ _ hw, ← Finset.card_filter]
  refine Finset.card_bij (fun v _ => v ++ [q, p]) ?_ ?_ ?_
  · intro v hv
    simp only [bridges, Finset.mem_filter, mem_words] at hv ⊢
    exact ⟨by simp [hv.1], l ++ [a, b] ++ v, by simp, by simpa using hv.2⟩
  · intro v _ v' _ h; exact (append_inj' h rfl).1
  · intro u hu
    simp only [bridges, Finset.mem_filter, mem_words] at hu ⊢
    obtain ⟨h1, y, h2, h3⟩ := hu
    have h4 : [q, p] <:+ u := by
      refine suffix_of_suffix_length_le (l₃ := l ++ [a, b] ++ u) ⟨y, h2.symm⟩ ⟨_, rfl⟩ (by simp [h1])
    obtain ⟨v, rfl⟩ := h4
    exact ⟨v, ⟨by simpa using h1, by simpa using h3⟩, rfl⟩

end

/-! ### The bounds -/

theorem loC_spec : 221 / 1000 * H ^ 100 ≤ (loC : ℚ) := by
  rw [H, div_pow]
  have : 221 * 1301939 ^ 100 < loC * (1000 * 1000000 ^ 100) := by
    rw [loC, mul_comm _ (1000 * 1000000 ^ 100)]; exact Nat.lt_mul_div_succ _ (by positivity)
  have : (221 * 1301939 ^ 100 : ℚ) < loC * (1000 * 1000000 ^ 100) := by exact_mod_cast this
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact this.le

theorem hiC_spec : (hiC : ℚ) ≤ 225 / 1000 * H ^ 100 := by
  rw [H, div_pow]
  have : hiC * (1000 * 1000000 ^ 100) ≤ 225 * 1301939 ^ 100 := Nat.div_mul_le_self _ _
  have : (hiC * (1000 * 1000000 ^ 100) : ℚ) ≤ 225 * 1301939 ^ 100 := by exact_mod_cast this
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  exact this

theorem bridge_arith {C D N x y : ℕ} {T : ℚ} (hC : 221 / 1000 * T ≤ C) (hD : D ≤ 225 / 1000 * T)
    (h1 : (C * y / 100000000 + 1) * x ≤ N * 100000000) (h2 : N * 100000000 ≤ D * y / 100000000 * x) :
    221 / 1000 * T * (x / 100000000) * (y / 100000000) ≤ (N : ℚ) ∧
      (N : ℚ) ≤ 225 / 1000 * T * (x / 100000000) * (y / 100000000) := by
  have h3 : C * y ≤ (C * y / 100000000 + 1) * 100000000 := by omega
  have h4 : D * y / 100000000 * 100000000 ≤ D * y := Nat.div_mul_le_self _ _
  generalize C * y / 100000000 + 1 = c at *
  generalize D * y / 100000000 = e at *
  have h1' : (c * x : ℚ) ≤ N * 100000000 := by exact_mod_cast h1
  have h2' : (N * 100000000 : ℚ) ≤ e * x := by exact_mod_cast h2
  have h3' : (C * y : ℚ) ≤ c * 100000000 := by exact_mod_cast h3
  have h4' : (e * 100000000 : ℚ) ≤ D * y := by exact_mod_cast h4
  have hx : (0 : ℚ) ≤ x := by positivity
  have hxy : (0 : ℚ) ≤ y * x := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3' hx
  have h6 := mul_le_mul_of_nonneg_right h4' hx
  have h7 := mul_le_mul_of_nonneg_right hC hxy
  have h8 := mul_le_mul_of_nonneg_right hD hxy
  constructor <;> linarith

theorem hundred {w z : Word} (hw : 0 < hh w) (hz : 0 < hh z) :
    221 / 1000 * H ^ 100 * hh w * hh z ≤ ((bridges w z 100).card : ℚ) ∧
    ((bridges w z 100).card : ℚ) ≤ 225 / 1000 * H ^ 100 * hh w * hh z := by
  obtain ⟨l, a, b, rfl⟩ := hh_ends hw
  obtain ⟨m, p, q, rfl⟩ := hh_ends hz
  obtain ⟨hw1, hw2⟩ := hh_pos.1 hw
  obtain ⟨hz1, hz2⟩ := hh_pos.1 hz
  have hk := numbered24.ix_lt _ (good24.st_lt _) hw2
  have ht := numbered24.ix_lt _ (good24.st_lt _) hz2
  have h := facts24.bridges _ ht
  simp only [bridgeOk, allB_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  have h := h _ (code_lt q p a b) _ hk
  have e1 : hs24.getD (L24.ix.getD (A24.st (l ++ [a, b])) 0) 0 = wt (l ++ [a, b]) := by
    rw [wt, ite_eq_left hw1, nw_live hw2]
  have e2 : hs24.getD (L24.ix.getD (A24.st (m ++ [p, q])) 0) 0 = wt (m ++ [p, q]) := by
    rw [wt, ite_eq_left hz1, nw_live hz2]
  rw [e1, e2] at h
  have e3 := card_bridges_eq hz hw 100
  rw [table] at e3
  rw [← e3] at h
  exact bridge_arith loC_spec hiC_spec h.1 h.2

theorem bridge_high (z : Word) (hz : 0 < hh z) (n : ℕ) : ∀ w, 0 < hh w →
    ((bridges w z (100 + n)).card : ℚ) ≤ 225 / 1000 * H ^ (100 + n) * hh w * hh z := by
  classical
  induction n with
  | zero => exact fun w hw => (hundred hw hz).2
  | succ n ih =>
    intro w hw
    have e : ∀ w j, ((bridges w z j).card : ℚ) =
        ∑ v ∈ words j, if Legal 24 (w ++ v ++ z.reverse) then 1 else 0 := by
      intro w j; rw [bridges, Finset.card_filter]; push_cast; rfl
    have key : ∀ c, ∑ v ∈ words (100 + n), (if Legal 24 (w ++ c :: v ++ z.reverse) then (1 : ℚ) else 0) ≤
        225 / 1000 * H ^ (100 + n) * hh (w ++ [c]) * hh z := by
      intro c
      by_cases hc : 0 < hh (w ++ [c])
      · refine le_trans (le_of_eq ?_) (ih _ hc)
        rw [e]; simp
      · rw [Finset.sum_eq_zero]
        · have := hh_nonneg (w ++ [c]); have := H_pos; positivity
        · intro v _
          rw [ite_eq_right]
          intro h
          obtain ⟨m, p, q, rfl⟩ := hh_ends hz
          refine hc (hh_mid (u₁ := [c]) (u₂ := v ++ [q, p]) (x := w ++ c :: v) hw hz (by simp) ?_)
          simpa using h
    rw [e, show 100 + (n + 1) = 100 + n + 1 by ring, sum_words_succ]
    refine (Finset.sum_le_sum fun c _ => key c).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h1 := hh_step hw
    have h2 : (0 : ℚ) ≤ 225 / 1000 * H ^ (100 + n) := by have := H_pos; positivity
    calc _ ≤ 225 / 1000 * H ^ (100 + n) * (H * hh w) * hh z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) hz.le
      _ = _ := by ring

end DelicateCompute
