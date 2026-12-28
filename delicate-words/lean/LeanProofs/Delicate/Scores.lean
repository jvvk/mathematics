/-
# Scores and walks in the automaton for periods up to 46
-/
import LeanProofs.Delicate.Weights
import LeanProofs.Delicate.Cert.Large
import LeanProofs.Delicate.Cert.Scores

namespace DelicateCompute

open Delicate.Ternary List

/-- Score table. -/
def gTab (K L : Live) (hs P : Array ℕ) : Array ℕ :=
  scores K (val0 K L hs P) (iter (valStep K) 491 (val0 K L hs P))

/-- Everything that the compiled checks say about the large automaton. -/
structure LargeCert (D : ℕ) (A : Aut) (L : Live) (hs : Array ℕ) (B : Aut) (K : Live) (P : Array ℕ) :
    Prop where
  root : B.rk 0 ≠ 0
  good : B.Good D
  ranked : Aut.Ranked B
  numbered : Numbered B K
  proj_zero : P.getD 0 0 = 0
  proj_go : ∀ v < B.n, ∀ e, P.getD (B.go v e) 0 = A.go (P.getD v 0) e
  proj_live : ∀ k < K.M, A.rk (P.getD (K.lv.getD k 0) 0) = 0
  walk : ∀ k < K.M, 35000 ≤ (iter (walkStep K (gTab K L hs P)) 300 (tab K.M fun _ => 0)).getD k 0

theorem exists_largeCert {d D : ℕ} (h : scoresOk d D = true) (hl : largeOk D = true) :
    ∀ A L hs, (A = build d ∧ L = (build d).view ∧ hs = (build d).view.weights) →
      ∃ B K P, LargeCert D A L hs B K P := by
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine ⟨build D, (build D).view, proj (build D) (build d), ?_⟩
  simp only [scoresOk, Bool.and_eq_true, bne_iff_ne, allB_iff, decide_eq_true_eq, beq_iff_eq, projOk] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, Aut.good_of_ok hl, Aut.ranked_of h1, numbered_of h2, h3,
    fun v hv e => by cases e; exacts [(h4 v hv).1, (h4 v hv).2], h5, h6⟩

theorem cert46 : ∃ B K P, LargeCert 46 A24 L24 hs24 B K P :=
  exists_largeCert scores_ok large_ok _ _ _ facts24.eq

/-- The automaton for periods up to 46, its live part and its projection to the small one. -/
noncomputable def A46 : Aut := cert46.choose
noncomputable def L46 : Live := cert46.choose_spec.choose
noncomputable def P46 : Array ℕ := cert46.choose_spec.choose_spec.choose
theorem facts46 : LargeCert 46 A24 L24 hs24 A46 L46 P46 := cert46.choose_spec.choose_spec.choose_spec

theorem good46 : A46.Good 46 := facts46.good
theorem numbered46 : Numbered A46 L46 := facts46.numbered
noncomputable def g46 : Array ℕ := gTab L46 L24 hs24 P46

theorem proj_run (β : List Bool) : P46.getD (A46.run 0 β) 0 = A24.run 0 β := by
  induction β using reverseRecOn with
  | nil => exact facts46.proj_zero
  | append_singleton β e ih =>
    rw [Aut.run_append, Aut.run_append, ← ih]
    exact facts46.proj_go _ (good46.ls_run β).1 e

/-- Legal for periods up to 46, in a live state. -/
def Live46 (w : Word) : Prop := Legal 46 w ∧ A46.rk (A46.st w) = 0

theorem Live46.ends {w : Word} (h : Live46 w) : ∃ l a b, w = l ++ [a, b] := by
  have h0 := h.2
  rcases w.eq_nil_or_concat with rfl | ⟨w, b, rfl⟩
  · exact absurd h0 facts46.root
  rcases w.eq_nil_or_concat with rfl | ⟨w, a, rfl⟩
  · exact absurd h0 facts46.root
  · exact ⟨w, a, b, by simp⟩

/-- Number of the state. -/
noncomputable def num (w : Word) : ℕ := L46.ix.getD (A46.st w) 0

theorem Live46.num_lt {w : Word} (h : Live46 w) : num w < L46.M :=
  numbered46.ix_lt _ (good46.st_lt _) h.2

theorem Live46.lv {w : Word} (h : Live46 w) : L46.lv.getD (num w) 0 = A46.st w :=
  numbered46.lv_ix _ (good46.st_lt _) h.2

theorem Live46.pos {w : Word} (h : Live46 w) : 0 < hh w := by
  refine hh_pos.2 ⟨fun u hu hl => h.1 u hu (by omega), ?_⟩
  have := facts46.proj_live _ h.num_lt
  rwa [h.lv, Aut.st, proj_run] at this

theorem Live46.val0 {w : Word} (h : Live46 w) :
    (val0 L46 L24 hs24 P46).getD (num w) 0 = wt w := by
  obtain ⟨h1, h2⟩ := hh_pos.1 h.pos
  rw [DelicateCompute.val0, tab_getD, ite_eq_left h.num_lt, h.lv, Aut.st, proj_run, wt,
    ite_eq_left h1, nw_live h2, Aut.st]

/-- Transitions of the numbered automaton on words. -/
theorem nx_snoc {l : Word} {a b c : Letter} (h : Live46 (l ++ [a, b])) (hbc : b ≠ c) :
    (Live46 (l ++ [a, b] ++ [c]) ∧ L46.nx (a != c) (num (l ++ [a, b])) = num (l ++ [a, b] ++ [c])) ∨
    (¬ Live46 (l ++ [a, b] ++ [c]) ∧ L46.nx (a != c) (num (l ++ [a, b])) = L46.M) := by
  have e : Live46 (l ++ [a, b] ++ [c]) ↔ A46.rej (A46.st (l ++ [a, b])) (a != c) = false ∧
      A46.rk (A46.go (A46.st (l ++ [a, b])) (a != c)) = 0 := by
    rw [Live46, good46.legal_snoc (by norm_num), Aut.st_snoc]
    have := h.1; tauto
  rw [numbered46.nx_eq _ h.num_lt, h.lv]
  by_cases hc : Live46 (l ++ [a, b] ++ [c])
  · exact Or.inl ⟨hc, by rw [ite_eq_left (e.1 hc), num, Aut.st_snoc]⟩
  · exact Or.inr ⟨hc, by rw [ite_eq_right fun h => hc (e.2 h)]⟩

/-! ### Total weight of continuations -/

open Classical in
/-- Total weight of the continuations of `w` of length `j` that stay legal up to period 46. -/
noncomputable def tot (w : Word) (j : ℕ) : ℚ :=
  ∑ v ∈ words j, if (∀ k ≤ j, 0 < hh (w ++ v.take k)) ∧ Legal 46 (w ++ v) then hh (w ++ v) else 0

theorem tot_nonneg (w : Word) (j : ℕ) : 0 ≤ tot w j :=
  Finset.sum_nonneg fun v _ => by split; exacts [hh_nonneg _, le_rfl]

theorem tot_succ {w : Word} (hw : 0 < hh w) (j : ℕ) : tot w (j + 1) = ∑ c, tot (w ++ [c]) j := by
  classical
  rw [tot, sum_words_succ']
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => ?_
  have : (∀ k ≤ j + 1, 0 < hh (w ++ (c :: v).take k)) ↔ ∀ k ≤ j, 0 < hh (w ++ [c] ++ v.take k) := by
    constructor
    · intro h k hk; simpa using h (k + 1) (by omega)
    · intro h k hk
      cases k with
      | zero => simpa using hw
      | succ k => simpa using h k (by omega)
  simp only [this, append_assoc, singleton_append]

/-- Discounted total weights do not increase. -/
theorem tot_step (j : ℕ) : ∀ w, 0 < hh w → tot w (j + 1) ≤ H * tot w j := by
  classical
  induction j with
  | zero =>
    intro w hw
    rw [tot_succ hw]
    simp only [tot, words, Finset.sum_singleton, append_nil, take_nil, nonpos_iff_eq_zero, forall_eq]
    by_cases h : Legal 46 w
    · simp only [hw, h, and_self, ite_true]
      refine (Finset.sum_le_sum fun c _ => ?_).trans (hh_step hw)
      split; exacts [le_rfl, hh_nonneg _]
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro c _; rw [ite_eq_right]
        exact fun hc => h (hc.2.infix ⟨[], [c], by simp⟩)
  | succ j ih =>
    intro w hw
    rw [tot_succ hw, tot_succ hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : 0 < hh (w ++ [c])
    · exact ih _ hc
    · have : ∀ i, tot (w ++ [c]) i = 0 := by
        intro i
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        intro h; exact hc (by simpa using h.1 0 (by omega))
      rw [this, this]; simp

theorem tot_mono {w : Word} (hw : 0 < hh w) (j i : ℕ) : tot w (j + i) ≤ H ^ i * tot w j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := mul_le_mul_of_nonneg_left ih H_pos.le
    calc _ ≤ H * tot w (j + i) := tot_step _ _ hw
      _ ≤ _ := this
      _ = _ := by ring

noncomputable def vals (j : ℕ) : Array ℕ := iter (valStep L46) j (val0 L46 L24 hs24 P46)

theorem vals_out (j : ℕ) : (vals j).getD L46.M 0 = 0 := by
  cases j with
  | zero => rw [vals, iter, val0, tab_getD]; simp only [lt_irrefl, ite_false]
  | succ j => rw [vals, iter_succ, valStep, tab_getD]; simp only [lt_irrefl, ite_false]

theorem vals_step {j k : ℕ} (hk : k < L46.M) : ((vals (j + 1)).getD k 0 : ℚ) * H ≤
    (vals j).getD (L46.nx false k) 0 + (vals j).getD (L46.nx true k) 0 := by
  have : (vals (j + 1)).getD k 0 = ((vals j).getD (L46.nx false k) 0 +
      (vals j).getD (L46.nx true k) 0) * 1000000 / 1301939 := by
    rw [vals, iter_succ, valStep, tab_getD, ite_eq_left hk]; rfl
  rw [this]
  generalize (vals j).getD (L46.nx false k) 0 = x
  generalize (vals j).getD (L46.nx true k) 0 = y
  have h : ((x + y) * 1000000 / 1301939 * 1301939 : ℕ) ≤ (x + y) * 1000000 := Nat.div_mul_le_self _ _
  have h' : (((x + y) * 1000000 / 1301939 : ℕ) : ℚ) * 1301939 ≤ (x + y) * 1000000 := by exact_mod_cast h
  rw [H]; linarith

theorem vals_le (j : ℕ) : ∀ w, Live46 w → H ^ j * ((vals j).getD (num w) 0 / 100000000) ≤ tot w j := by
  classical
  induction j with
  | zero =>
    intro w hw
    have hp := hw.pos
    rw [vals, iter, hw.val0]
    simp only [tot, words, Finset.sum_singleton, append_nil, take_nil, nonpos_iff_eq_zero, forall_eq,
      hp, hw.1, and_self, ite_true, pow_zero, one_mul]
    rfl
  | succ j ih =>
    intro w hw
    obtain ⟨l, a, b, rfl⟩ := hw.ends
    have hab := ends_ne (by norm_num) hw.1
    rw [tot_succ hw.pos]
    have key : ∀ c, (if b ≠ c then H ^ j * ((vals j).getD (L46.nx (a != c) (num (l ++ [a, b]))) 0 /
        100000000) else 0) ≤ tot (l ++ [a, b] ++ [c]) j := by
      intro c
      split
      case isFalse => exact tot_nonneg _ _
      case isTrue hbc =>
        rcases nx_snoc hw hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact ih _ h1
        · rw [h2, vals_out]; simpa using tot_nonneg _ _
    refine le_trans ?_ (Finset.sum_le_sum fun c _ => key c)
    rw [sum_letters a b hab fun e => H ^ j * (((vals j).getD (L46.nx e (num (l ++ [a, b]))) 0 : ℚ) /
        100000000)]
    have h1 := vals_step (j := j) hw.num_lt
    have h2 : (0 : ℚ) ≤ H ^ j := pow_nonneg H_pos.le _
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    rw [pow_succ]
    linarith

theorem vals_tot {x : Word} (hx : Live46 x) (j i : ℕ) :
    H ^ j * ((vals (j + i)).getD (num x) 0 / 100000000) ≤ tot x j := by
  have h3 := (vals_le (j + i) x hx).trans (tot_mono hx.pos j i)
  rw [add_comm j i, pow_add, mul_assoc, add_comm i j] at h3
  exact le_of_mul_le_mul_left h3 (pow_pos H_pos _)

/-! ### The score -/

/-- The other letter that may follow `w` in place of `c`. -/
def alt (w : Word) (c : Letter) : Letter :=
  match w.reverse with
  | b :: a :: _ => nxt a b (a == c)
  | _ => c

theorem alt_eq (l : Word) (a b c : Letter) : alt (l ++ [a, b]) c = nxt a b (a == c) := by simp [alt]

theorem alt_spec : ∀ a b c : Letter, a ≠ b → b ≠ c → nxt a b (a == c) ≠ c ∧ b ≠ nxt a b (a == c) ∧
    (a != nxt a b (a == c)) = !(a != c) := by decide

open Classical in
/-- Score of the replacement of `c` after `w`. -/
noncomputable def score (w : Word) (c : Letter) : ℚ :=
  if alt w c ≠ c ∧ Live46 (w ++ [alt w c]) then (g46.getD (num (w ++ [alt w c])) 0 : ℚ) / 1000 else 0

theorem score_spec (w : Word) (c : Letter) (h : 42 / 100 < score w c) :
    alt w c ≠ c ∧ 0 < hh (w ++ [alt w c]) ∧ ∀ j ≤ 491,
      score w c * H ^ j * hh (w ++ [alt w c]) ≤ tot (w ++ [alt w c]) j := by
  by_cases hc : alt w c ≠ c ∧ Live46 (w ++ [alt w c])
  swap
  · rw [score, ite_eq_right hc] at h; norm_num at h
  refine ⟨hc.1, hc.2.pos, fun j hj => ?_⟩
  rw [score, ite_eq_left hc]
  generalize w ++ [alt w c] = x at *
  obtain ⟨-, hx⟩ := hc
  have h1 : g46.getD (num x) 0 = (vals 491).getD (num x) 0 * 1000 / wt x := by
    rw [g46, gTab, scores, tab_getD, ite_eq_left hx.num_lt, hx.val0]; rfl
  have h2 : (g46.getD (num x) 0 * wt x : ℚ) ≤ (vals 491).getD (num x) 0 * 1000 := by
    rw [h1]; exact_mod_cast Nat.div_mul_le_self _ _
  have h5 : H ^ j * ((vals 491).getD (num x) 0 / 100000000) ≤ tot x j := by
    have := vals_tot hx j (491 - j)
    rwa [Nat.add_sub_cancel' hj] at this
  refine le_trans ?_ h5
  have h6 : (0 : ℚ) ≤ H ^ j := pow_nonneg H_pos.le _
  have h7 := mul_le_mul_of_nonneg_left h2 h6
  rw [hh]
  linarith

/-! ### Walks -/

theorem g46_out : g46.getD L46.M 0 = 0 := by
  rw [g46, gTab, scores, tab_getD]; simp only [lt_irrefl, ite_false]

noncomputable def excess (n : ℕ) : Array ℕ := iter (walkStep L46 g46) n (tab L46.M fun _ => 0)

/-- One step of the recursion for the least excess, on words. -/
theorem excess_step {l : Word} {a b c : Letter} (h : Live46 (l ++ [a, b]))
    (h' : Live46 (l ++ [a, b] ++ [c])) (n : ℕ) :
    ((excess (n + 1)).getD (num (l ++ [a, b])) 0 : ℚ) ≤
      1000 * max (score (l ++ [a, b]) c - 42 / 100) 0 +
        (excess n).getD (num (l ++ [a, b] ++ [c])) 0 := by
  have hab := ends_ne (by norm_num) h.1
  have hbc := ((good46.legal_snoc (by norm_num)).1 h'.1).2.1
  have h1 : L46.nx (a != c) (num (l ++ [a, b])) = num (l ++ [a, b] ++ [c]) := by
    rcases nx_snoc h hbc with h1 | h1
    exacts [h1.2, absurd h' h1.1]
  obtain ⟨h2, h3, h4⟩ := alt_spec a b c hab hbc
  have h5 : ((g46.getD (L46.nx (!(a != c)) (num (l ++ [a, b]))) 0 - 420 : ℕ) : ℚ) ≤
      1000 * max (score (l ++ [a, b]) c - 42 / 100) 0 := by
    rcases nx_snoc h h3 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h4] at h7
      rw [h7, score, alt_eq, ite_eq_left ⟨h2, h6⟩]
      generalize g46.getD _ 0 = x
      rcases le_total 420 x with hx | hx
      · rw [Nat.cast_sub hx]
        have := le_max_left ((x : ℚ) / 1000 - 42 / 100) 0
        push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le hx]
        have := le_max_right ((x : ℚ) / 1000 - 42 / 100) 0
        push_cast; linarith
    · rw [h4] at h7
      rw [h7, g46_out]
      have := le_max_right (score (l ++ [a, b]) c - 42 / 100) 0
      simp
  have h8 : (excess (n + 1)).getD (num (l ++ [a, b])) 0 ≤
      (g46.getD (L46.nx (!(a != c)) (num (l ++ [a, b]))) 0 - 420) +
        (excess n).getD (num (l ++ [a, b] ++ [c])) 0 := by
    have h9 : ∀ d, (excess n).getD (num (l ++ [a, b] ++ [c])) d =
        (excess n).getD (num (l ++ [a, b] ++ [c])) 0 := by
      intro d
      cases n with
      | zero => rw [excess, iter, tab_getD, tab_getD, ite_eq_left h'.num_lt, ite_eq_left h'.num_lt]
      | succ n =>
        rw [excess, iter_succ, walkStep, tab_getD, tab_getD, ite_eq_left h'.num_lt,
          ite_eq_left h'.num_lt]
    have h10 : (excess (n + 1)).getD (num (l ++ [a, b])) 0 =
        min ((g46.getD (L46.nx true (num (l ++ [a, b]))) 0 - 420) +
            (excess n).getD (L46.nx false (num (l ++ [a, b]))) 1000000000)
          ((g46.getD (L46.nx false (num (l ++ [a, b]))) 0 - 420) +
            (excess n).getD (L46.nx true (num (l ++ [a, b]))) 1000000000) := by
      rw [excess, iter_succ, walkStep, tab_getD, ite_eq_left h.num_lt]; rfl
    rw [h10]
    cases he : (a != c)
    · rw [he] at h1
      refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [h1, h9]; rfl
    · rw [he] at h1
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [h1, h9]; rfl
  have h8' : ((excess (n + 1)).getD (num (l ++ [a, b])) 0 : ℚ) ≤
      ((g46.getD (L46.nx (!(a != c)) (num (l ++ [a, b]))) 0 - 420 : ℕ) : ℚ) +
        (excess n).getD (num (l ++ [a, b] ++ [c])) 0 := by exact_mod_cast h8
  linarith

theorem score_walk (x : Word) (i₀ : ℕ) (hx : Legal 46 x) (h0 : 100 ≤ i₀) (h1 : i₀ + 400 ≤ x.length) :
    35 ≤ ∑ i ∈ Finset.range 300, max (score (x.take (i₀ + i)) (x.getD (i₀ + i) 0) - 42 / 100) 0 := by
  have hl : ∀ i ≤ 300, Live46 (x.take (i₀ + i)) := by
    intro i hi
    refine ⟨hx.infix (take_prefix _ _).isInfix, ?_⟩
    refine good46.live (v := x.drop (i₀ + i)) (by norm_num) facts46.ranked ?_ ?_ ?_
    · rwa [take_append_drop]
    · rw [length_take]; omega
    · rw [length_drop]; omega
  have key : ∀ n i, i + n ≤ 300 → ((excess n).getD (num (x.take (i₀ + i))) 0 : ℚ) ≤
      1000 * ∑ r ∈ Finset.range n,
        max (score (x.take (i₀ + (i + r))) (x.getD (i₀ + (i + r)) 0) - 42 / 100) 0 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [excess, iter, tab_getD]; simp
    | succ n ih =>
      intro i hi
      have h2 := hl i (by omega)
      have h3 := hl (i + 1) (by omega)
      have e : x.take (i₀ + (i + 1)) = x.take (i₀ + i) ++ [x.getD (i₀ + i) 0] := by
        rw [← add_assoc, take_add_one, getD_eq_getElem _ _ (by omega : i₀ + i < x.length),
          getElem?_eq_getElem (by omega)]
        rfl
      have h4 := ih (i + 1) (by omega)
      rw [e] at h3 h4
      obtain ⟨l, a, b, hab⟩ := h2.ends
      rw [Finset.sum_range_succ', add_zero]
      have h5 := excess_step (n := n) (hab ▸ h2) (hab ▸ h3)
      rw [← hab] at h5
      have h6 : ∀ r, i + 1 + r = i + (r + 1) := fun r => by ring
      simp only [h6] at h4
      linarith
  have h2 := key 300 0 (by omega)
  have h3 : 35000 ≤ (excess 300).getD (num (x.take (i₀ + 0))) 0 :=
    facts46.walk _ (hl 0 (by omega)).num_lt
  have h3' : (35000 : ℚ) ≤ (excess 300).getD (num (x.take (i₀ + 0))) 0 := by exact_mod_cast h3
  simp only [zero_add] at h2
  linarith

end DelicateCompute
