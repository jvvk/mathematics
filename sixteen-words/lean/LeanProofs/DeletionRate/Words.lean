import LeanProofs.DeletionRate.Chain

/-!
# From configurations to words, and one measure for all inputs

For a path `s` (a function `ℕ → Bool` whose misses copy forward), `ell n x s i` lists the requested bits at the
matches in `[i, n)` followed by the terminal bit. Its head is `s i`, its number of switches `tsw` equals the number
of switching matches `asw`, and it determines the path (`path_eq_of_ell`). The fibre of a path in configuration space
lies in a cylinder of mass `(1/2) r ^ asw (1 - r) ^ (n - L)` (`cyl_mass`). Grouping configurations with `L = m` by
their word and terminal bit gives `Gv_le`.

`mu m w = 1 / (2 m C(m-1, tsw w))` sums to one over words of length `m` (`sum_mu`) and dominates
`r ^ tsw w / (2 m (1 + r) ^ (m - 1))` for every `r ≥ 0` (`mu_ge`).
-/

namespace DeletionCover.Rate

open Finset

/-! ### Switch counts of words -/

/-- Number of adjacent unequal pairs. -/
def tsw : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a = b then 0 else 1) + tsw (b :: l)

theorem tsw_cons_cons (a b : Bool) (l : List Bool) :
    tsw (a :: b :: l) = (if a = b then 0 else 1) + tsw (b :: l) := rfl

theorem tsw_le : ∀ w : List Bool, tsw w ≤ w.length - 1
  | [] => by simp [tsw]
  | [_] => by simp [tsw]
  | a :: b :: l => by
    have := tsw_le (b :: l)
    rw [tsw_cons_cons]; simp only [List.length_cons] at *; split_ifs <;> omega

theorem tsw_replicate (b : Bool) : ∀ m, tsw (List.replicate m b) = 0
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [show List.replicate (m + 2) b = b :: b :: List.replicate m b from rfl, tsw_cons_cons, if_pos rfl,
      zero_add, ← List.replicate_succ]
    exact tsw_replicate b (m + 1)

theorem tsw_append_single : ∀ (a : Bool) (l : List Bool) (b : Bool),
    tsw ((a :: l) ++ [b]) = tsw (a :: l) + (if (a :: l).getLast (by simp) = b then 0 else 1)
  | a, [], b => by by_cases h : a = b <;> simp [tsw, h]
  | a, c :: l, b => by
    have ih := tsw_append_single c l b
    rw [List.cons_append, List.cons_append, tsw_cons_cons, ← List.cons_append, ih, tsw_cons_cons,
      List.getLast_cons_cons]
    ring

theorem sum_bool_tsw_append (w : List Bool) (hw : w ≠ []) (r : ℝ) :
    ∑ b : Bool, r ^ tsw (w ++ [b]) = (1 + r) * r ^ tsw w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp only [tsw_append_single, pow_add, Fintype.sum_bool]
  cases (a :: l).getLast (by simp) <;> simp <;> ring

theorem tsw_cons_of_ne_nil (b : Bool) (y : List Bool) (hy : y ≠ []) :
    tsw (b :: y) = (if b = y.head hy then 0 else 1) + tsw y := by
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hy
  rfl

/-- Sums of a function of the switch count over all words of length `m' + 1`. -/
theorem sum_words_tsw (f : ℕ → ℝ) : ∀ m' : ℕ,
    ∑ w ∈ words (m' + 1), f (tsw w) = ∑ k ∈ range (m' + 1), 2 * (m'.choose k : ℝ) * f k
  | 0 => by
    rw [sum_words_succ, words_zero]
    simp [tsw]
  | m' + 1 => by
    have ih := sum_words_tsw f m'
    have ih' := sum_words_tsw (fun k => f (k + 1)) m'
    rw [sum_words_succ, sum_comm]
    have hstep : ∀ y ∈ words (m' + 1), ∑ b : Bool, f (tsw (b :: y)) = f (tsw y) + f (tsw y + 1) := by
      intro y hy
      have hy0 : y ≠ [] := by
        intro h; have := mem_words.mp hy; rw [h] at this; simp at this
      simp only [tsw_cons_of_ne_nil _ _ hy0, Fintype.sum_bool]
      cases y.head hy0 <;> simp [add_comm]
    rw [sum_congr rfl hstep, sum_add_distrib, ih, ih']
    -- Pascal's rule
    rw [sum_range_succ' (fun k => 2 * ((m' + 1).choose k : ℝ) * f k)]
    simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, Nat.cast_one]
    rw [sum_range_succ' (fun k => 2 * (m'.choose k : ℝ) * f k)]
    have hlast : ∑ k ∈ range (m' + 1), 2 * (m'.choose (k + 1) : ℝ) * f (k + 1) =
        ∑ k ∈ range m', 2 * (m'.choose (k + 1) : ℝ) * f (k + 1) := by
      rw [sum_range_succ]; simp [Nat.choose_succ_self]
    rw [← hlast]
    have : ∀ k ∈ range (m' + 1), 2 * ((m'.choose k : ℝ) + (m'.choose (k + 1) : ℝ)) * f (k + 1) =
        2 * (m'.choose (k + 1) : ℝ) * f (k + 1) + 2 * (m'.choose k : ℝ) * f (k + 1) := by
      intro k _; ring
    rw [sum_congr rfl this, sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    ring

/-! ### The universal measure on words -/

/-- `mu m w = 1 / (2 m C(m - 1, tsw w))`: a uniform number of switches, then a uniform set of switch places. -/
noncomputable def mu (m : ℕ) (w : List Bool) : ℝ := 1 / (2 * m * ((m - 1).choose (tsw w) : ℝ))

theorem mu_nonneg (m : ℕ) (w : List Bool) : 0 ≤ mu m w := by
  unfold mu; positivity

theorem sum_mu {m : ℕ} (hm : 1 ≤ m) : ∑ w ∈ words m, mu m w = 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold mu
  rw [sum_words_tsw (fun k => 1 / (2 * ((m' + 1 : ℕ) : ℝ) * (((m' + 1) - 1).choose k : ℝ))) m']
  simp only [Nat.add_sub_cancel]
  have : ∀ k ∈ range (m' + 1), 2 * (m'.choose k : ℝ) * (1 / (2 * ((m' + 1 : ℕ) : ℝ) * (m'.choose k : ℝ)))
      = 1 / ((m' + 1 : ℕ) : ℝ) := by
    intro k hk
    have hc : (0 : ℝ) < m'.choose k := by
      exact_mod_cast Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk)
    field_simp
  rw [sum_congr rfl this]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem choose_mul_pow_le (N t : ℕ) {r : ℝ} (hr : 0 ≤ r) : (N.choose t : ℝ) * r ^ t ≤ (1 + r) ^ N := by
  rcases Nat.lt_or_ge N t with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp; positivity
  · rw [add_comm, add_pow]
    calc (N.choose t : ℝ) * r ^ t = r ^ t * 1 ^ (N - t) * (N.choose t : ℝ) := by ring
      _ ≤ ∑ k ∈ range (N + 1), r ^ k * 1 ^ (N - k) * (N.choose k : ℝ) :=
        single_le_sum (f := fun k => r ^ k * 1 ^ (N - k) * (N.choose k : ℝ))
          (fun k _ => by positivity) (mem_range.mpr (by omega))

theorem mu_ge {m : ℕ} (hm : 1 ≤ m) {w : List Bool} (hw : w ∈ words m) {r : ℝ} (hr : 0 ≤ r) :
    r ^ tsw w / (2 * m * (1 + r) ^ (m - 1)) ≤ mu m w := by
  have ht : tsw w ≤ m - 1 := by have := tsw_le w; rw [mem_words.mp hw] at this; exact this
  have hc : (0 : ℝ) < ((m - 1).choose (tsw w) : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb := choose_mul_pow_le (m - 1) (tsw w) hr
  unfold mu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * m)]

/-! ### Paths and their words -/

variable (n : ℕ) (x : ℕ → Bool)

/-- Misses copy the next requested bit. -/
def PL (s : ℕ → Bool) : Prop := ∀ j < n, s j ≠ x j → s j = s (j + 1)

theorem PL_path (e : Fin (n + 1) → Bool) : PL n x (path x e) :=
  fun _ hj hm => path_miss x e hj hm

/-- The matched input values in `[i, n)`, in order. -/
def mlist (s : ℕ → Bool) (i : ℕ) : List Bool :=
  if i < n then (if s i = x i then x i :: mlist s (i + 1) else mlist s (i + 1)) else []
termination_by n - i

theorem mlist_lt (s : ℕ → Bool) {i : ℕ} (h : i < n) :
    mlist n x s i = if s i = x i then x i :: mlist n x s (i + 1) else mlist n x s (i + 1) := by
  rw [mlist, if_pos h]

theorem mlist_ge (s : ℕ → Bool) {i : ℕ} (h : n ≤ i) : mlist n x s i = [] := by
  rw [mlist, if_neg (by omega)]

/-- Requested bits at the matches in `[i, n)`, then the terminal bit. -/
def ell (s : ℕ → Bool) (i : ℕ) : List Bool := mlist n x s i ++ [s n]

/-- Switching matches in `[i, n)`. -/
def asw (s : ℕ → Bool) (i : ℕ) : ℕ := ((Ico i n).filter fun j => s j = x j ∧ s (j + 1) ≠ s j).card

/-- Matches in `[i, n)`. -/
def cntI (s : ℕ → Bool) (i : ℕ) : ℕ := ((Ico i n).filter fun j => s j = x j).card

theorem Ico_eq_insert {i : ℕ} (h : i < n) : Ico i n = insert i (Ico (i + 1) n) := by
  ext j; simp; omega

theorem card_filter_Ico_succ (p : ℕ → Prop) [DecidablePred p] {i : ℕ} (h : i < n) :
    ((Ico i n).filter p).card = (if p i then 1 else 0) + ((Ico (i + 1) n).filter p).card := by
  rw [Ico_eq_insert n h, filter_insert]
  split_ifs with hp
  · rw [card_insert_of_notMem (by simp)]; ring
  · simp

theorem ell_lt (s : ℕ → Bool) {i : ℕ} (h : i < n) :
    ell n x s i = if s i = x i then x i :: ell n x s (i + 1) else ell n x s (i + 1) := by
  unfold ell; rw [mlist_lt n x s h]; split_ifs <;> rfl

theorem head_ell {s : ℕ → Bool} (hs : PL n x s) :
    ∀ d i, n - i = d → i ≤ n → (ell n x s i).head? = some (s i) := by
  intro d
  induction d with
  | zero =>
    intro i hd hi
    have : i = n := by omega
    rw [this]
    simp [ell, mlist_ge n x s le_rfl]
  | succ d ih =>
    intro i hd hi
    have hin : i < n := by omega
    rw [ell_lt n x s hin]
    split_ifs with hm
    · simp [hm]
    · rw [ih (i + 1) (by omega) (by omega), hs i hin hm]

theorem ell_ne_nil (s : ℕ → Bool) (i : ℕ) : ell n x s i ≠ [] := by simp [ell]

theorem tsw_ell {s : ℕ → Bool} (hs : PL n x s) :
    ∀ d i, n - i = d → i ≤ n → tsw (ell n x s i) = asw n x s i := by
  intro d
  induction d with
  | zero =>
    intro i hd hi
    have : i = n := by omega
    rw [this]
    simp [ell, mlist_ge n x s le_rfl, tsw, asw]
  | succ d ih =>
    intro i hd hi
    have hin : i < n := by omega
    rw [ell_lt n x s hin, asw, card_filter_Ico_succ n _ hin, ← asw, ← ih (i + 1) (by omega) (by omega)]
    split_ifs with hm h1 h1
    · -- match and switch
      have hh := head_ell n x hs _ (i + 1) rfl (by omega)
      obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil (ell_ne_nil n x s (i + 1))
      rw [hcl] at hh ⊢
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [tsw_cons_cons, hh, ← hm]
      simp [h1.2.symm]
    · -- match, no switch
      have hh := head_ell n x hs _ (i + 1) rfl (by omega)
      obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil (ell_ne_nil n x s (i + 1))
      rw [hcl] at hh ⊢
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [tsw_cons_cons, hh, ← hm]
      have : s (i + 1) = s i := by
        by_contra hne; exact h1 ⟨hm, hne⟩
      simp [this]
    · exact absurd h1.1 hm
    · simp

theorem length_mlist (s : ℕ → Bool) : ∀ d i, n - i = d → (mlist n x s i).length = cntI n x s i := by
  intro d
  induction d with
  | zero =>
    intro i hd
    rw [mlist_ge n x s (by omega), cntI, Ico_eq_empty_of_le (by omega)]; rfl
  | succ d ih =>
    intro i hd
    have hin : i < n := by omega
    rw [mlist_lt n x s hin, cntI, card_filter_Ico_succ n _ hin, ← cntI, ← ih (i + 1) (by omega)]
    split_ifs <;> simp [add_comm]

theorem mlist_sublist (xs : List Bool) (hn : xs.length = n) (hx : ∀ j (h : j < xs.length), x j = xs[j])
    (s : ℕ → Bool) : ∀ d i, n - i = d → (mlist n x s i).Sublist (xs.drop i) := by
  intro d
  induction d with
  | zero => intro i hd; rw [mlist_ge n x s (by omega)]; exact List.nil_sublist _
  | succ d ih =>
    intro i hd
    have hin : i < n := by omega
    have hdrop : xs.drop i = xs[i]'(by omega) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    rw [mlist_lt n x s hin, hdrop, ← hx i (by omega)]
    split_ifs
    · exact (ih (i + 1) (by omega)).cons_cons _
    · exact (ih (i + 1) (by omega)).cons _

/-- Two paths with the same `ell` agree up to `n`. -/
theorem path_eq_of_ell {s s' : ℕ → Bool} (hs : PL n x s) (hs' : PL n x s')
    (h : ell n x s 0 = ell n x s' 0) : ∀ i ≤ n, s i = s' i ∧ ell n x s i = ell n x s' i := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, h⟩
    have h1 := head_ell n x hs _ 0 rfl (by omega)
    have h2 := head_ell n x hs' _ 0 rfl (by omega)
    rw [h] at h1; rw [h1] at h2; exact Option.some.inj h2
  | succ i ih =>
    intro hi
    obtain ⟨hsi, hel⟩ := ih (by omega)
    have hin : i < n := by omega
    have hel' : ell n x s (i + 1) = ell n x s' (i + 1) := by
      have e1 := ell_lt n x s hin
      have e2 := ell_lt n x s' hin
      by_cases hm : s i = x i
      · have hm' : s' i = x i := hsi ▸ hm
        rw [if_pos hm] at e1; rw [if_pos hm'] at e2
        have := hel; rw [e1, e2] at this; exact (List.cons.inj this).2
      · have hm' : ¬ s' i = x i := hsi ▸ hm
        rw [if_neg hm] at e1; rw [if_neg hm'] at e2
        rw [← e1, ← e2]; exact hel
    refine ⟨?_, hel'⟩
    have h1 := head_ell n x hs _ (i + 1) rfl hi
    have h2 := head_ell n x hs' _ (i + 1) rfl hi
    rw [hel'] at h1; rw [h1] at h2; exact Option.some.inj h2

/-! ### Cylinders and the bound on `Gv` -/

/-- Coordinate constraints met by every configuration whose path is `s` on `[0, n]`. -/
def cyl (s : ℕ → Bool) (j : Fin (n + 1)) (d : Bool) : Bool :=
  if (j : ℕ) < n then (if s j = x j then (if s (j + 1) = s j then true else d) else !d) else (d == s n)

theorem cyl_of_path (e : Fin (n + 1) → Bool) (s : ℕ → Bool) (h : ∀ i ≤ n, path x e i = s i)
    (j : Fin (n + 1)) : cyl n x s j (e j) = true := by
  obtain ⟨j, hjn⟩ := j
  unfold cyl
  simp only
  split_ifs with hj hm hs
  · rfl
  · have hp : path x e j = if e ⟨j, hjn⟩ then x j else path x e (j + 1) := path_lt x e hj
    cases hej : e ⟨j, hjn⟩
    · exfalso
      rw [hej, if_neg (by simp), h j (by omega), h (j + 1) (by omega)] at hp
      exact hs hp.symm
    · rfl
  · have hp : path x e j = if e ⟨j, hjn⟩ then x j else path x e (j + 1) := path_lt x e hj
    cases hej : e ⟨j, hjn⟩
    · rfl
    · exfalso
      rw [hej, if_pos rfl, h j (by omega)] at hp
      exact hm hp
  · have hjl : (⟨j, hjn⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    have := h n le_rfl
    rw [path_ge x e le_rfl] at this
    rw [hjl, this]; simp

theorem cyl_mass (r : ℝ) (s : ℕ → Bool) :
    ∑ e : Fin (n + 1) → Bool, nu r e * (if ∀ j, cyl n x s j (e j) = true then 1 else 0) =
      (1 / 2) * ((1 - r) ^ (n - cntI n x s 0) * r ^ asw n x s 0) := by
  rw [sum_nu_cyl, Fin.prod_univ_castSucc]
  have hlast : ∑ d : Bool, pw r (Fin.last n) d * (if cyl n x s (Fin.last n) d = true then 1 else 0) =
      1 / 2 := by
    simp only [pw, cyl, Fin.val_last, lt_irrefl, if_false, Fintype.sum_bool]
    cases s n <;> simp
  have hj : ∀ i : Fin n, ∑ d : Bool, pw r i.castSucc d * (if cyl n x s i.castSucc d = true then 1 else 0) =
      (if s i = x i then 1 else 1 - r) * (if s i = x i ∧ s (i + 1) ≠ s i then r else 1) := by
    intro i
    simp only [pw, cyl, Fin.coe_castSucc, i.isLt, if_true, Fintype.sum_bool]
    by_cases hm : s i = x i <;> by_cases hs : s (i + 1) = s i <;> simp [hm, hs] <;>
      (rw [← hm]; simp [hs])
  rw [hlast, prod_congr rfl (fun i _ => hj i),
    Fin.prod_univ_eq_prod_range
      (fun i => (if s i = x i then 1 else 1 - r) * (if s i = x i ∧ s (i + 1) ≠ s i then r else 1)) n,
    prod_mul_distrib, prod_ite, prod_ite, prod_const_one, prod_const_one, prod_const, prod_const,
    one_mul, mul_one]
  have hc := card_filter_add_card_filter_not (s := range n) (fun j => s j = x j)
  have h1 : (filter (fun j => ¬ s j = x j) (range n)).card = n - cntI n x s 0 := by
    unfold cntI; rw [← range_eq_Ico]; simp only [card_range] at hc; omega
  have h2 : (filter (fun j => s j = x j ∧ s (j + 1) ≠ s j) (range n)).card = asw n x s 0 := by
    unfold asw; rw [← range_eq_Ico]
  rw [h1, h2]; ring

theorem Gv_le (xs : List Bool) (hn : xs.length = n) (hx : ∀ j (h : j < xs.length), x j = xs[j])
    (m : ℕ) (hm1 : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Gv n x m r ≤ (1 - r) ^ (n - m) * (1 + r) *
      ∑ w ∈ (words m).filter (fun w => w.Sublist xs), (1 / 2) * r ^ tsw w := by
  classical
  set T := ((words m).filter (fun w => w.Sublist xs)) ×ˢ (univ : Finset Bool) with hT
  set key : (Fin (n + 1) → Bool) → List Bool × Bool :=
    fun e => (mlist n x (path x e) 0, e (Fin.last n)) with hkey
  set S := (univ : Finset (Fin (n + 1) → Bool)).filter (fun e => L x e = m) with hS
  have hcnt : ∀ e : Fin (n + 1) → Bool, cntI n x (path x e) 0 = L x e := by
    intro e; unfold cntI L cntW; rw [range_eq_Ico]
  have hmaps : ∀ e ∈ S, key e ∈ T := by
    intro e he
    simp only [hS, mem_filter, mem_univ, true_and] at he
    simp only [hT, hkey, mem_product, mem_filter, mem_words, mem_univ, and_true]
    refine ⟨?_, ?_⟩
    · rw [length_mlist n x _ _ 0 rfl, hcnt, he]
    · simpa using mlist_sublist n x xs hn hx (path x e) _ 0 rfl
  have hG : Gv n x m r = ∑ e ∈ S, nu r e := by
    unfold Gv; rw [hS, sum_filter]; apply sum_congr rfl; intro e _; split_ifs <;> simp
  rw [hG, ← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ y ∈ T, ∑ e ∈ S.filter (fun e => key e = y), nu r e ≤
      (1 / 2) * ((1 - r) ^ (n - m) * r ^ tsw (y.1 ++ [y.2])) := by
    intro y _
    by_cases hne : (S.filter (fun e => key e = y)).Nonempty
    · obtain ⟨e0, he0⟩ := hne
      simp only [hS, mem_filter, mem_univ, true_and] at he0
      have hsub : ∀ e ∈ S.filter (fun e => key e = y), ∀ j, cyl n x (path x e0) j (e j) = true := by
        intro e he
        simp only [hS, mem_filter, mem_univ, true_and] at he
        have hk := he.2.trans he0.2.symm
        simp only [hkey, Prod.mk.injEq] at hk
        have hell : ell n x (path x e) 0 = ell n x (path x e0) 0 := by
          unfold ell; rw [path_ge x e le_rfl, path_ge x e0 le_rfl, hk.1, hk.2]
        exact cyl_of_path n x e _ fun i hi =>
          (path_eq_of_ell n x (PL_path n x e) (PL_path n x e0) hell i hi).1
      have hasw : asw n x (path x e0) 0 = tsw (y.1 ++ [y.2]) := by
        rw [← tsw_ell n x (PL_path n x e0) _ 0 rfl (by omega), ← he0.2]
        simp only [hkey, ell, path_ge x e0 le_rfl]
      calc ∑ e ∈ S.filter (fun e => key e = y), nu r e
          ≤ ∑ e ∈ univ.filter (fun e => ∀ j, cyl n x (path x e0) j (e j) = true), nu r e :=
            sum_le_sum_of_subset_of_nonneg
              (fun e he => by simpa using hsub e he)
              (fun e _ _ => nu_nonneg hr0 hr1 e)
        _ = ∑ e : Fin (n + 1) → Bool,
              nu r e * (if ∀ j, cyl n x (path x e0) j (e j) = true then 1 else 0) := by
            rw [sum_filter]; apply sum_congr rfl; intro e _; split_ifs <;> simp
        _ = _ := by rw [cyl_mass, hcnt, he0.1, hasw]
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      have : 0 ≤ 1 - r := by linarith
      positivity
  calc _ ≤ ∑ y ∈ T, (1 / 2) * ((1 - r) ^ (n - m) * r ^ tsw (y.1 ++ [y.2])) := sum_le_sum hfib
    _ = ∑ w ∈ (words m).filter (fun w => w.Sublist xs), (1 - r) ^ (n - m) * (1 + r) * ((1 / 2) * r ^ tsw w) := by
        rw [hT, sum_product]
        apply sum_congr rfl
        intro w hw
        have hw0 : w ≠ [] := by
          intro h; simp only [mem_filter, mem_words] at hw; rw [h] at hw; simp at hw; omega
        have := sum_bool_tsw_append w hw0 r
        dsimp only
        rw [← mul_sum, ← mul_sum, this]; ring
    _ = _ := by rw [mul_sum]

end DeletionCover.Rate
