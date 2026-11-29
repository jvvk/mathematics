import LeanProofs.Prism.Runs

/-!
# Stanley EC1 supplement 4.7(b): the count `f(w)` for one cyclic word (paper, Lemma runs)

For a cyclic word `w` of length `m` in `t, b`, `trace (P w) = (q-1)^m + (q-1) ∏ wt`, the product running over the `m`
cyclically adjacent pairs, with weight `q - 1` for a repeated letter and `1` for a change (`trace_Pw`). This is the
paper's `f(w) = (q-1)^(m-r) χ_{C_r}(q)` written uniformly (`(q-1)^(m-r) = ∏ wt` when there are `r` changes, and the
constant words fit the same formula).

The proof follows the paper: a repeated letter can be dropped at the cost of a factor `q - 1` (`Pw_del`, from
`T^2 = (q-1) T`: only the last choice of a run matters); a word whose only repetition is round the corner is rotated
first (`trace (XY) = trace (YX)`); and a word with no repetition alternates, so its trace is `χ_{C_r}(q)`.
-/

namespace Prism

open Matrix Finset

variable (q : ℕ)

/-- The matrix of one letter: `false` = top (`T`), `true` = bottom (`B`). -/
def Xm (x : Bool) : Matrix (Column q) (Column q) ℤ := if x then Bt q else Tt q

/-- The ordered product of a word. -/
def Pw (l : List Bool) : Matrix (Column q) (Column q) ℤ := (l.map (Xm q)).prod

/-- Weight of an adjacent pair. -/
def wW (x y : Bool) : ℤ := if x = y then (q : ℤ) - 1 else 1

/-- The product of the weights of the linearly adjacent pairs. -/
def linW : List Bool → ℤ
  | [] => 1
  | [_] => 1
  | x :: y :: t => wW q x y * linW (y :: t)

/-- The product of the weights of the cyclically adjacent pairs. -/
def cycW (l : List Bool) : ℤ := linW q l * wW q (l.getLastD false) (l.headD false)

lemma Xm_sq (x : Bool) : Xm q x * Xm q x = ((q : ℤ) - 1) • Xm q x := by
  cases x
  · exact Tt_sq q
  · exact Bt_sq q

lemma trace_Xm (x : Bool) : trace (Xm q x) = (q : ℤ) * (q - 1) := by
  cases x
  · exact trace_Tt q
  · exact trace_Bt q

lemma Pw_cons (x : Bool) (l : List Bool) : Pw q (x :: l) = Xm q x * Pw q l := by simp [Pw]

lemma Pw_append (l l' : List Bool) : Pw q (l ++ l') = Pw q l * Pw q l' := by simp [Pw]

/-- **Dropping a repeated letter.** -/
lemma Pw_del (l1 : List Bool) (x : Bool) (l2 : List Bool) :
    Pw q (l1 ++ x :: x :: l2) = ((q : ℤ) - 1) • Pw q (l1 ++ x :: l2) := by
  rw [Pw_append, Pw_cons, Pw_cons, ← Matrix.mul_assoc (Xm q x), Xm_sq, Matrix.smul_mul, Matrix.mul_smul, Pw_append,
    Pw_cons]

lemma linW_del : ∀ (l1 : List Bool) (x : Bool) (l2 : List Bool),
    linW q (l1 ++ x :: x :: l2) = ((q : ℤ) - 1) * linW q (l1 ++ x :: l2)
  | [], x, l2 => by simp [linW, wW]
  | [a], x, l2 => by simp only [List.singleton_append, linW, wW, ite_true]; ring
  | a :: b :: l1, x, l2 => by
    simp only [List.cons_append, linW]
    have := linW_del (b :: l1) x l2
    simp only [List.cons_append] at this
    rw [this]; ring

lemma headD_del (l1 : List Bool) (x : Bool) (l2 : List Bool) :
    (l1 ++ x :: x :: l2).headD false = (l1 ++ x :: l2).headD false := by
  cases l1 <;> rfl

lemma getLastD_del : ∀ (l1 : List Bool) (x : Bool) (l2 : List Bool) (d : Bool),
    (l1 ++ x :: x :: l2).getLastD d = (l1 ++ x :: l2).getLastD d
  | [], x, l2, d => by simp [List.getLastD_cons]
  | a :: l1, x, l2, d => by simp only [List.cons_append, List.getLastD_cons]; exact getLastD_del l1 x l2 a

lemma cycW_del (l1 : List Bool) (x : Bool) (l2 : List Bool) :
    cycW q (l1 ++ x :: x :: l2) = ((q : ℤ) - 1) * cycW q (l1 ++ x :: l2) := by
  unfold cycW; rw [linW_del, headD_del, getLastD_del]; ring

/-! ### Rotation -/

lemma linW_cons (x : Bool) (t : List Bool) (ht : t ≠ []) : linW q (x :: t) = wW q x (t.headD false) * linW q t := by
  cases t with
  | nil => exact absurd rfl ht
  | cons y t => rfl

lemma linW_snoc : ∀ (t : List Bool) (x : Bool), t ≠ [] → linW q (t ++ [x]) = linW q t * wW q (t.getLastD false) x
  | [], _, h => absurd rfl h
  | [a], x, _ => by simp [linW]
  | a :: b :: t, x, _ => by
    simp only [List.cons_append, linW]
    have := linW_snoc (b :: t) x (by simp)
    simp only [List.cons_append] at this
    rw [this, mul_assoc]
    rfl

lemma wW_comm (x y : Bool) : wW q x y = wW q y x := by unfold wW; by_cases h : x = y <;> simp [h, eq_comm]

lemma cycW_rotate (x : Bool) (t : List Bool) (ht : t ≠ []) : cycW q (t ++ [x]) = cycW q (x :: t) := by
  unfold cycW
  rw [linW_snoc q t x ht, linW_cons q x t ht]
  have h1 : (t ++ [x]).getLastD false = x := by simp
  have h2 : (t ++ [x]).headD false = t.headD false := by cases t <;> simp_all
  have h3 : (x :: t).getLastD false = t.getLastD false := by
    cases t with
    | nil => exact absurd rfl ht
    | cons y t => simp [List.getLastD_cons]
  rw [h1, h2, h3]
  simp only [List.headD_cons]
  rw [wW_comm q x (t.headD false)]
  ring

lemma trace_Pw_rotate (x : Bool) (t : List Bool) : trace (Pw q (t ++ [x])) = trace (Pw q (x :: t)) := by
  rw [Pw_append, Pw_cons]
  simp only [Pw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  exact Matrix.trace_mul_comm _ _

/-! ### Words with no repeated letter alternate -/

/-- The alternating word of length `k` starting with `x`. -/
def alt : Bool → ℕ → List Bool
  | _, 0 => []
  | x, k + 1 => x :: alt (!x) k

lemma alt_of_chain : ∀ (x : Bool) (t : List Bool), List.IsChain (· ≠ ·) (x :: t) → x :: t = alt x (t.length + 1)
  | x, [], _ => rfl
  | x, y :: t, h => by
    rw [List.isChain_cons_cons] at h
    have hy : y = !x := by cases x <;> cases y <;> simp_all
    subst hy
    have := alt_of_chain (!x) t h.2
    conv_lhs => rw [this]
    rfl

lemma alt_two (x : Bool) (s : ℕ) : alt x (2 * (s + 1)) = x :: (!x) :: alt x (2 * s) := by
  rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring]
  simp only [alt, Bool.not_not]

lemma Pw_alt (x : Bool) : ∀ s, Pw q (alt x (2 * s)) = (Xm q x * Xm q (!x)) ^ s
  | 0 => by simp [alt, Pw]
  | s + 1 => by
    rw [alt_two, Pw_cons, Pw_cons, Pw_alt x s, pow_succ', Matrix.mul_assoc]

lemma getLastD_alt_odd (x : Bool) : ∀ (s : ℕ) (d : Bool), (alt x (2 * s + 1)).getLastD d = x
  | 0, d => by simp [alt]
  | s + 1, d => by
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by ring]
    show (x :: (!x) :: alt (!!x) (2 * s + 1)).getLastD d = x
    rw [Bool.not_not]; simp only [List.getLastD_cons]
    exact getLastD_alt_odd x s _

lemma getLastD_alt_even (x : Bool) (s : ℕ) : (alt x (2 * (s + 1))).getLastD false = !x := by
  rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring]
  show (x :: alt (!x) (2 * s + 1)).getLastD false = !x
  rw [List.getLastD_cons]
  exact getLastD_alt_odd (!x) s _

lemma linW_chain : ∀ l : List Bool, List.IsChain (· ≠ ·) l → linW q l = 1
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons] at h
    simp only [linW, wW, h.1, ite_false, one_mul]
    exact linW_chain (y :: t) h.2

lemma chain_alt (x : Bool) : ∀ k, List.IsChain (· ≠ ·) (alt x k)
  | 0 => by simp [alt]
  | 1 => by simp [alt]
  | k + 2 => by
    simp only [alt]
    rw [List.isChain_cons_cons]
    refine ⟨by cases x <;> simp, ?_⟩
    have := chain_alt (!x) (k + 1)
    simpa [alt] using this

/-- A word with a repeated adjacent pair. -/
lemma exists_rep : ∀ l : List Bool, ¬ List.IsChain (· ≠ ·) l → ∃ l1 x l2, l = l1 ++ x :: x :: l2
  | [], h => absurd List.isChain_nil h
  | [a], h => absurd (List.isChain_singleton a) h
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : a = b
    · exact ⟨[], a, t, by rw [hab]; rfl⟩
    · obtain ⟨l1, x, l2, e⟩ := exists_rep (b :: t) fun h' => h ⟨hab, h'⟩
      exact ⟨a :: l1, x, l2, by rw [e]; rfl⟩

/-- **Lemma runs.** `trace (P w) = (q-1)^m + (q-1) ∏ wt` for a cyclic word of length `m ≥ 1`. -/
theorem trace_Pw : ∀ (m : ℕ) (l : List Bool), l.length = m + 1 →
    trace (Pw q l) = ((q : ℤ) - 1) ^ (m + 1) + ((q : ℤ) - 1) * cycW q l := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- a repeated letter can be dropped
  have reduce : ∀ (l1 : List Bool) (x : Bool) (l2 : List Bool), (l1 ++ x :: x :: l2).length = m + 1 →
      trace (Pw q (l1 ++ x :: x :: l2)) = ((q : ℤ) - 1) ^ (m + 1) + ((q : ℤ) - 1) * cycW q (l1 ++ x :: x :: l2) := by
    intro l1 x l2 hlen
    have hlen' : (l1 ++ x :: l2).length = (m - 1) + 1 := by simp at hlen ⊢; omega
    have hm : 1 ≤ m := by simp at hlen; omega
    rw [Pw_del, trace_smul, ih (m - 1) (by omega) _ hlen', cycW_del, smul_eq_mul]
    rw [show m + 1 = (m - 1 + 1) + 1 by omega]; ring
  intro l hl
  by_cases hc : List.IsChain (· ≠ ·) l
  · cases l with
    | nil => simp at hl
    | cons x t =>
      by_cases ht : t = []
      · subst ht
        have hm0 : m = 0 := by simp at hl; omega
        subst hm0
        simp only [Pw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one, trace_Xm,
          cycW, linW, wW, List.getLastD_cons, List.getLastD_nil, List.headD_cons, ite_true, zero_add, pow_one]
        ring
      · obtain ⟨a, ha⟩ : ∃ a, t.getLast? = some a := Option.isSome_iff_exists.mp (by simp [ht])
        by_cases hhl : a = x
        · -- the only repetition is round the corner: rotate
          have hnc : ¬ List.IsChain (· ≠ ·) (t ++ [x]) := by
            intro h
            rw [List.isChain_append] at h
            exact h.2.2 a ha x (by simp) hhl
          obtain ⟨l1, y, l2, e⟩ := exists_rep _ hnc
          rw [← trace_Pw_rotate q x t, ← cycW_rotate q x t ht, e]
          exact reduce l1 y l2 (by rw [← e]; simp at hl ⊢; omega)
        · -- no repetition at all: the word alternates and has even length
          have e := alt_of_chain x t hc
          have hlast : (alt x (t.length + 1)).getLastD false = a := by
            rw [← e, List.getLastD_cons, List.getLastD_eq_getLast?, ha]; rfl
          obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (t.length + 1)
          · obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
            rw [e, hk, Pw_alt]
            have hcyc : cycW q (alt x (2 * (s + 1))) = 1 := by
              unfold cycW
              rw [linW_chain q _ (chain_alt x _), getLastD_alt_even, alt_two]
              simp only [List.headD_cons, wW]
              cases x <;> simp
            rw [hcyc]
            have hm : m + 1 = 2 * (s + 1) := by simp at hl; omega
            rw [hm]
            cases x
            · exact (trace_TB_pow q (s + 1) (by omega)).trans (by ring)
            · exact (trace_BT_pow q (s + 1) (by omega)).trans (by ring)
          · rw [hk] at hlast
            rw [getLastD_alt_odd] at hlast
            exact absurd hlast.symm hhl
  · obtain ⟨l1, y, l2, e⟩ := exists_rep l hc
    subst e; exact reduce l1 y l2 hl

end Prism
