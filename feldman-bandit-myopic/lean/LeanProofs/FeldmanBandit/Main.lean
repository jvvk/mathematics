import Mathlib

/-!
# Myopic play is optimal in the `m`-armed Feldman bandit

One arm wins with probability `a`, every other arm with probability `b`; weights `w` are the
(unnormalised) prior on which arm is the `a`-arm. The proof is an induction on the regret:
instead of the gain `T_i V - T_j V` of a favoured arm we track the *regret* of an arm `j`,
`V_{n+1} - T_j V_n`. Its three properties (`Good`) need no continuity
argument and treat `a > b` and `a < b` together: weights are compared after multiplying by `a - b`.
-/

open Finset

namespace FeldmanBandit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiply the weight of arm `i` by `c` and every other weight by `d`. -/
def play (c d : ℝ) (i : ι) (w : ι → ℝ) : ι → ℝ := fun h ↦ (if h = i then c else d) * w h

omit [Fintype ι] in
lemma play_comm (c d c' d' : ℝ) (i j : ι) (w : ι → ℝ) :
    play c d i (play c' d' j w) = play c' d' j (play c d i w) := by
  funext h; simp only [play]; ring

omit [Fintype ι] in
lemma play_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (i : ι) {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h : ι) : 0 ≤ play c d i w h := by
  unfold play; split_ifs <;> exact mul_nonneg ‹_› (hw h)

variable [Nonempty ι]

/-- Bellman value with `n` plays left, for utility `φ` of the number of further wins. -/
noncomputable def value (a b : ℝ) : ℕ → (ℕ → ℝ) → (ι → ℝ) → ℝ
  | 0, φ, w => φ 0 * ∑ h, w h
  | n + 1, φ, w => univ.sup' univ_nonempty fun i ↦
      value a b n (fun x ↦ φ (x + 1)) (play a b i w) + value a b n φ (play (1 - a) (1 - b) i w)

/-- Play arm `i` now, then optimally for `n` further plays. -/
noncomputable def act (a b : ℝ) (n : ℕ) (φ : ℕ → ℝ) (i : ι) (w : ι → ℝ) : ℝ :=
  value a b n (fun x ↦ φ (x + 1)) (play a b i w) + value a b n φ (play (1 - a) (1 - b) i w)

/-- What is lost by playing `j` first. -/
noncomputable def regret (a b : ℝ) (n : ℕ) (φ : ℕ → ℝ) (j : ι) (w : ι → ℝ) : ℝ :=
  value a b (n + 1) φ w - act a b n φ j w

/-- `i` is a myopic choice at weights `w`. -/
def Fav (a b : ℝ) (i : ι) (w : ι → ℝ) : Prop := ∀ h, (a - b) * w h ≤ (a - b) * w i

variable {a b : ℝ}

lemma value_succ (n : ℕ) (φ : ℕ → ℝ) (w : ι → ℝ) :
    value a b (n + 1) φ w = univ.sup' univ_nonempty fun i ↦ act a b n φ i w := rfl

lemma act_le_value (n : ℕ) (φ : ℕ → ℝ) (i : ι) (w : ι → ℝ) :
    act a b n φ i w ≤ value a b (n + 1) φ w := by
  rw [value_succ]; exact le_sup' (fun i ↦ act a b n φ i w) (mem_univ i)

lemma value_eq_act {n : ℕ} {φ : ℕ → ℝ} {i : ι} {w : ι → ℝ}
    (h : ∀ j, act a b n φ j w ≤ act a b n φ i w) : value a b (n + 1) φ w = act a b n φ i w :=
  le_antisymm (by rw [value_succ]; exact sup'_le _ _ fun j _ ↦ h j) (act_le_value n φ i w)

omit [Fintype ι] [Nonempty ι] in
lemma play_perm (c d : ℝ) (σ : Equiv.Perm ι) (i : ι) (w : ι → ℝ) :
    play c d i (w ∘ σ) = play c d (σ i) w ∘ σ := by
  funext h; simp [play]

lemma value_perm (σ : Equiv.Perm ι) (n : ℕ) :
    ∀ (φ : ℕ → ℝ) (w : ι → ℝ), value a b n φ (w ∘ σ) = value a b n φ w := by
  induction n with
  | zero => intro φ w; simp only [value, Function.comp]; rw [Equiv.sum_comp σ w]
  | succ n ih =>
    intro φ w
    have key : ∀ i, act a b n φ i (w ∘ σ) = act a b n φ (σ i) w := by
      intro i; simp only [act, play_perm, ih]
    rw [value_succ, value_succ]
    apply le_antisymm
    · exact sup'_le _ _ fun i _ ↦ by
        rw [key]; exact le_sup' (fun i ↦ act a b n φ i w) (mem_univ _)
    · refine sup'_le _ _ fun i _ ↦ ?_
      have := act_le_value (a := a) (b := b) n φ (σ.symm i) (w ∘ σ)
      rwa [key, σ.apply_symm_apply] at this

lemma regret_perm (σ : Equiv.Perm ι) (n : ℕ) (φ : ℕ → ℝ) (j : ι) (w : ι → ℝ) :
    regret a b n φ j (w ∘ σ) = regret a b n φ (σ j) w := by
  simp only [regret, act, play_perm, value_perm]

lemma regret_nonneg (n : ℕ) (φ : ℕ → ℝ) (j : ι) (w : ι → ℝ) : 0 ≤ regret a b n φ j w :=
  sub_nonneg.2 (act_le_value n φ j w)

/-- The interchange identity: `i` then `j` and `j` then `i` give the same four outcomes. -/
lemma act_sub_act (n : ℕ) (φ : ℕ → ℝ) (i j : ι) (w : ι → ℝ) :
    act a b (n + 1) φ i w - act a b (n + 1) φ j w =
      regret a b n (fun x ↦ φ (x + 1)) j (play a b i w)
        + regret a b n φ j (play (1 - a) (1 - b) i w)
        - regret a b n (fun x ↦ φ (x + 1)) i (play a b j w)
        - regret a b n φ i (play (1 - a) (1 - b) j w) := by
  have e : ∀ k, act a b (n + 1) φ k w = value a b (n + 1) (fun x ↦ φ (x + 1)) (play a b k w)
      + value a b (n + 1) φ (play (1 - a) (1 - b) k w) := fun _ ↦ rfl
  rw [e, e]
  simp only [regret, act]
  rw [play_comm a b a b j i, play_comm (1 - a) (1 - b) a b j i,
    play_comm a b (1 - a) (1 - b) j i, play_comm (1 - a) (1 - b) (1 - a) (1 - b) j i]
  ring

/-- `w'` is at least as bad for arm `j` as `w`: a lower score `(a - b) * w j` for `j`, a higher score for
every other arm. (For `a < b` a higher score means a smaller weight.) -/
def Worse (a b : ℝ) (j : ι) (w w' : ι → ℝ) : Prop :=
  (a - b) * w' j ≤ (a - b) * w j ∧ ∀ h, h ≠ j → (a - b) * w h ≤ (a - b) * w' h

/-- `w` and `w'` agree except possibly at arms ranked below `j` in both. -/
def Agree (a b : ℝ) (j : ι) (w w' : ι → ℝ) : Prop :=
  w j = w' j ∧ ∀ h, w h = w' h ∨ ((a - b) * w h ≤ (a - b) * w j ∧ (a - b) * w' h ≤ (a - b) * w j)

/-- The induction hypothesis: three properties of the regret. -/
structure Good (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (a b : ℝ) (n : ℕ) : Prop where
  zero : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav a b j w →
    regret a b n φ j w = 0
  mono : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (j : ι) (w w' : ι → ℝ), (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) →
    Worse a b j w w' → regret a b n φ j w ≤ regret a b n φ j w'
  indep : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (j : ι) (w w' : ι → ℝ), (∀ h, 0 ≤ w h) → (∀ h, 0 ≤ w' h) →
    Agree a b j w w' → regret a b n φ j w = regret a b n φ j w'

omit [DecidableEq ι] in
lemma exists_fav (a b : ℝ) (w : ι → ℝ) : ∃ i, Fav a b i w := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun h ↦ (a - b) * w h) univ_nonempty
  exact ⟨i, fun h ↦ hi h (mem_univ h)⟩

/-- It is enough to compare weights that share a favoured arm. -/
lemma good_of_gain {n : ℕ}
    (A : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (i j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav a b i w →
      act a b n φ j w ≤ act a b n φ i w)
    (B : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (i j : ι) (w w' : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) →
      (∀ h, 0 ≤ w' h) → Fav a b i w → Fav a b i w' → Worse a b j w w' →
      act a b n φ i w - act a b n φ j w ≤ act a b n φ i w' - act a b n φ j w')
    (C : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (i j : ι) (w w' : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) →
      (∀ h, 0 ≤ w' h) → Fav a b i w → Fav a b i w' → (a - b) * w j < (a - b) * w i →
      Agree a b j w w' →
      act a b n φ i w - act a b n φ j w = act a b n φ i w' - act a b n φ j w') :
    Good ι a b n := by
  have val : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (i : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav a b i w →
      value a b (n + 1) φ w = act a b n φ i w := fun φ hφ i w hw hi ↦
    value_eq_act fun j ↦ A φ hφ i j w hw hi
  have Z : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav a b j w →
      regret a b n φ j w = 0 := fun φ hφ j w hw hj ↦ by
    rw [regret, val φ hφ j w hw hj, sub_self]
  -- one step with a common favoured arm
  have S : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (i j : ι) (w w' : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) →
      (∀ h, 0 ≤ w' h) → Fav a b i w → Fav a b i w' → Worse a b j w w' →
      regret a b n φ j w ≤ regret a b n φ j w' := fun φ hφ i j w w' hij hw hw' hi hi' hww ↦ by
    rw [regret, regret, val φ hφ i w hw hi, val φ hφ i w' hw' hi']
    exact B φ hφ i j w w' hij hw hw' hi hi' hww
  refine ⟨Z, ?_, ?_⟩
  · intro φ hφ j w w' hw hw' ⟨h1, h2⟩
    by_cases hj : Fav a b j w
    · rw [Z φ hφ j w hw hj]; exact regret_nonneg _ _ _ _
    obtain ⟨i, hi⟩ := exists_fav a b w
    obtain ⟨k, hk⟩ := exists_fav a b w'
    have hij : i ≠ j := by rintro rfl; exact hj hi
    have hkj : k ≠ j := by
      rintro rfl
      refine hj fun h ↦ ?_
      by_cases hh : h = k
      · rw [hh]
      · exact (h2 h hh).trans ((hk h).trans h1)
    -- lower `j`; raise `k` to the level of `i`; raise `k` to its final level; raise the rest
    let u1 : ι → ℝ := Function.update (Function.update w j (w' j)) k (w i)
    let u2 : ι → ℝ := Function.update (Function.update w j (w' j)) k (w' k)
    have u1j : u1 j = w' j := by simp [u1, hkj.symm]
    have u2j : u2 j = w' j := by simp [u2, hkj.symm]
    have u1k : u1 k = w i := by simp [u1]
    have u2k : u2 k = w' k := by simp [u2]
    have u1h : ∀ h, h ≠ j → h ≠ k → u1 h = w h := fun h a b ↦ by simp [u1, a, b]
    have u2h : ∀ h, h ≠ j → h ≠ k → u2 h = w h := fun h a b ↦ by simp [u2, a, b]
    have u1i : u1 i = w i := by
      by_cases e : i = k
      · rw [e, u1k, e]
      · exact u1h i hij e
    have n1 : ∀ h, 0 ≤ u1 h := fun h ↦ by
      by_cases e : h = k
      · rw [e, u1k]; exact hw i
      by_cases e' : h = j
      · rw [e', u1j]; exact hw' j
      rw [u1h h e' e]; exact hw h
    have n2 : ∀ h, 0 ≤ u2 h := fun h ↦ by
      by_cases e : h = k
      · rw [e, u2k]; exact hw' k
      by_cases e' : h = j
      · rw [e', u2j]; exact hw' j
      rw [u2h h e' e]; exact hw h
    have f1 : ∀ h, (a - b) * u1 h ≤ (a - b) * w i := fun h ↦ by
      by_cases e : h = k
      · rw [e, u1k]
      by_cases e' : h = j
      · rw [e', u1j]; exact h1.trans (hi j)
      rw [u1h h e' e]; exact hi h
    have f2 : ∀ h, (a - b) * u2 h ≤ (a - b) * w' k := fun h ↦ by
      by_cases e : h = k
      · rw [e, u2k]
      by_cases e' : h = j
      · rw [e', u2j]; exact hk j
      rw [u2h h e' e]; exact (h2 h e').trans (hk h)
    have s1 : regret a b n φ j w ≤ regret a b n φ j u1 := by
      refine S φ hφ i j w u1 hij hw n1 hi (fun h ↦ by rw [u1i]; exact f1 h)
        ⟨by rw [u1j]; exact h1, ?_⟩
      intro h hh
      by_cases e : h = k
      · rw [e, u1k]; exact hi k
      · rw [u1h h hh e]
    have s2 : regret a b n φ j u1 ≤ regret a b n φ j u2 := by
      refine S φ hφ k j u1 u2 hkj n1 n2 (fun h ↦ by rw [u1k]; exact f1 h)
        (fun h ↦ by rw [u2k]; exact f2 h) ⟨by rw [u1j, u2j], ?_⟩
      intro h hh
      by_cases e : h = k
      · rw [e, u1k, u2k]; exact (h2 i hij).trans (hk i)
      · rw [u1h h hh e, u2h h hh e]
    have s3 : regret a b n φ j u2 ≤ regret a b n φ j w' := by
      refine S φ hφ k j u2 w' hkj n2 hw' (fun h ↦ by rw [u2k]; exact f2 h) hk ⟨by rw [u2j], ?_⟩
      intro h hh
      by_cases e : h = k
      · rw [e, u2k]
      · rw [u2h h hh e]; exact h2 h hh
    exact s1.trans (s2.trans s3)
  · intro φ hφ j w w' hw hw' ⟨h1, h2⟩
    by_cases hj : Fav a b j w
    · rw [Z φ hφ j w hw hj, Z φ hφ j w' hw' fun h ↦ ?_]
      rw [← h1]
      rcases h2 h with e | e
      · rw [← e]; exact hj h
      · exact e.2
    obtain ⟨i, hi⟩ := exists_fav a b w
    have hlt : (a - b) * w j < (a - b) * w i := by
      by_contra hc
      exact hj fun h ↦ (hi h).trans (not_lt.1 hc)
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    have ei : w i = w' i := (h2 i).resolve_right fun e ↦ absurd e.1 (not_le.2 hlt)
    have hi' : Fav a b i w' := fun h ↦ by
      rw [← ei]
      rcases h2 h with e | e
      · rw [← e]; exact hi h
      · exact e.2.trans hlt.le
    rw [regret, regret, val φ hφ i w hw hi, val φ hφ i w' hw' hi']
    exact C φ hφ i j w w' hij hw hw' hi hi' hlt ⟨h1, h2⟩

lemma act_zero (φ : ℕ → ℝ) (i j : ι) (w : ι → ℝ) :
    act a b 0 φ i w - act a b 0 φ j w = (φ 1 - φ 0) * ((a - b) * w i - (a - b) * w j) := by
  have e : ∀ (c d : ℝ) (k : ι), ∑ h, play c d k w h = d * ∑ h, w h + (c - d) * w k := by
    intro c d k
    have : ∀ h, play c d k w h = d * w h + (if h = k then (c - d) * w h else 0) := by
      intro h; unfold play; split_ifs <;> ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  simp only [act, value, e]; ring

lemma good_zero : Good ι a b 0 := by
  have hd : ∀ φ : ℕ → ℝ, Monotone φ → 0 ≤ φ 1 - φ 0 := fun φ hφ ↦ sub_nonneg.2 (hφ zero_le_one)
  apply good_of_gain
  · intro φ hφ i j w _ hi
    have := act_zero (a := a) (b := b) φ i j w
    nlinarith [mul_nonneg (hd φ hφ) (sub_nonneg.2 (hi j))]
  · intro φ hφ i j w w' hij _ _ _ _ hww
    rw [act_zero, act_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hww.1, hww.2 i hij]) (hd φ hφ)
  · intro φ hφ i j w w' _ _ _ _ _ hlt h
    rw [act_zero, act_zero, ← h.1, (h.2 i).resolve_right fun e ↦ absurd e.1 (not_le.2 hlt)]

omit [Fintype ι] [Nonempty ι] in
lemma scale_le {c x y : ℝ} (hc : 0 ≤ c) (h : (a - b) * x ≤ (a - b) * y) :
    (a - b) * (c * x) ≤ (a - b) * (c * y) := by
  have := mul_le_mul_of_nonneg_left h hc; linarith [mul_left_comm (a-b) c x, mul_left_comm (a-b) c y]

lemma good_succ (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) {n : ℕ} (H : Good ι a b n) :
    Good ι a b (n + 1) := by
  have ha' : 0 ≤ 1 - a := sub_nonneg.2 ha1
  have hb' : 0 ≤ 1 - b := sub_nonneg.2 hb1
  have hs : ∀ φ : ℕ → ℝ, Monotone φ → Monotone fun x ↦ φ (x + 1) :=
    fun φ hφ x y hxy ↦ hφ (Nat.add_le_add_right hxy 1)
  -- after a loss of `j`, the favoured arm `i` stays favoured
  have L : ∀ (i j : ι) (w : ι → ℝ), (∀ h, 0 ≤ w h) → Fav a b i w → i ≠ j →
      Fav a b i (play (1 - a) (1 - b) j w) := by
    intro i j w hw hi hij h
    have h0 := scale_le hb' (hi h)
    simp only [play, ite_eq_right hij]
    split_ifs
    · nlinarith [mul_nonneg (mul_self_nonneg (a - b)) (hw h)]
    · exact h0
  -- the gain of a favoured arm
  have G : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (i j : ι) (w : ι → ℝ), i ≠ j → (∀ h, 0 ≤ w h) →
      Fav a b i w → act a b (n + 1) φ i w - act a b (n + 1) φ j w =
      regret a b n (fun x ↦ φ (x + 1)) j (play a b i w)
        + regret a b n φ j (play (1 - a) (1 - b) i w)
        - regret a b n (fun x ↦ φ (x + 1)) i (play a b j w) := by
    intro φ hφ i j w hij hw hi
    rw [act_sub_act, H.zero φ hφ i _ (play_nonneg ha' hb' j hw) (L i j w hw hi hij), sub_zero]
  apply good_of_gain
  · intro φ hφ i j w hw hi
    by_cases hij : i = j
    · rw [hij]
    have hg := G φ hφ i j w hij hw hi
    have h1 := regret_nonneg (a := a) (b := b) n φ j (play (1 - a) (1 - b) i w)
    have h2 : regret a b n (fun x ↦ φ (x + 1)) i (play a b j w)
        ≤ regret a b n (fun x ↦ φ (x + 1)) j (play a b i w) := by
      have e := regret_perm (a := a) (b := b) (Equiv.swap i j) n (fun x ↦ φ (x + 1)) j (play a b j w)
      rw [Equiv.swap_apply_right] at e
      rw [← e]
      refine H.mono _ (hs φ hφ) j _ _ (fun h ↦ play_nonneg ha hb j hw _)
        (play_nonneg ha hb i hw) ⟨?_, ?_⟩
      · simp only [Function.comp, Equiv.swap_apply_right, play, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
        exact scale_le hb (hi j)
      · intro h hh
        by_cases e : h = i
        · subst e
          simp only [Function.comp, Equiv.swap_apply_left, play, ite_true]
          exact scale_le ha (hi j)
        · simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne e hh, play, ite_eq_right e, ite_eq_right hh]
          exact le_rfl
    linarith
  · intro φ hφ i j w w' hij hw hw' hi hi' ⟨h1, h2⟩
    rw [G φ hφ i j w hij hw hi, G φ hφ i j w' hij hw' hi']
    have mv : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → Worse a b j (play c d i w) (play c d i w') := by
      intro c d hc hd
      constructor
      · simp only [play, ite_eq_right hij.symm]; exact scale_le hd h1
      · intro h hh; simp only [play]; split_ifs
        · exact scale_le hc (h2 h hh)
        · exact scale_le hd (h2 h hh)
    have m1 := H.mono _ (hs φ hφ) j _ _ (play_nonneg ha hb i hw) (play_nonneg ha hb i hw')
      (mv a b ha hb)
    have m2 := H.mono φ hφ j _ _ (play_nonneg ha' hb' i hw) (play_nonneg ha' hb' i hw')
      (mv _ _ ha' hb')
    -- arm `i` in `play a b j`: first ignore the bystanders, then compare
    let v : ι → ℝ := fun h ↦ if h = j then a * w' j else if h = i then b * w' i else b * w h
    have hv : ∀ h, 0 ≤ v h := fun h ↦ by
      simp only [v]; split_ifs
      exacts [mul_nonneg ha (hw' j), mul_nonneg hb (hw' i), mul_nonneg hb (hw h)]
    have m3 : regret a b n (fun x ↦ φ (x + 1)) i (play a b j w')
        = regret a b n (fun x ↦ φ (x + 1)) i v := by
      refine H.indep _ (hs φ hφ) i _ _ (play_nonneg ha hb j hw') hv ⟨by simp [v, play, hij], ?_⟩
      intro h
      by_cases e : h = j
      · left; subst e; simp [v, play]
      by_cases e' : h = i
      · left; subst e'; simp [v, play, e]
      right
      simp only [v, play, ite_eq_right e, ite_eq_right e', ite_eq_right hij]
      exact ⟨scale_le hb (hi' h), scale_le hb ((h2 h e).trans (hi' h))⟩
    have m4 : regret a b n (fun x ↦ φ (x + 1)) i v
        ≤ regret a b n (fun x ↦ φ (x + 1)) i (play a b j w) := by
      refine H.mono _ (hs φ hφ) i _ _ hv (play_nonneg ha hb j hw) ⟨?_, ?_⟩
      · simp only [v, play, ite_eq_right hij, ite_true]; exact scale_le hb (h2 i hij)
      · intro h hh
        by_cases e : h = j
        · subst e; simp only [v, play, ite_true]; exact scale_le ha h1
        · simp only [v, play, ite_eq_right e, ite_eq_right hh]; exact le_rfl
    linarith
  · intro φ hφ i j w w' hij hw hw' hi hi' hlt ⟨h1, h2⟩
    rw [G φ hφ i j w hij hw hi, G φ hφ i j w' hij hw' hi']
    have ei : w i = w' i := (h2 i).resolve_right fun e ↦ absurd e.1 (not_le.2 hlt)
    have mv : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → Agree a b j (play c d i w) (play c d i w') := by
      intro c d hc hd
      refine ⟨by simp only [play]; rw [h1], fun h ↦ ?_⟩
      by_cases e : h = i
      · left; subst e; simp only [play]; rw [ei]
      rcases h2 h with e' | e'
      · left; simp only [play]; rw [e']
      · right; simp only [play, ite_eq_right e, ite_eq_right hij.symm]
        exact ⟨scale_le hd e'.1, scale_le hd e'.2⟩
    rw [H.indep _ (hs φ hφ) j _ _ (play_nonneg ha hb i hw) (play_nonneg ha hb i hw') (mv a b ha hb),
      H.indep φ hφ j _ _ (play_nonneg ha' hb' i hw) (play_nonneg ha' hb' i hw') (mv _ _ ha' hb')]
    congr 1
    refine H.indep _ (hs φ hφ) i _ _ (play_nonneg ha hb j hw) (play_nonneg ha hb j hw')
      ⟨by simp only [play]; rw [ei], fun h ↦ ?_⟩
    by_cases e : h = j
    · left; subst e; simp only [play]; rw [h1]
    right
    simp only [play, ite_eq_right e, ite_eq_right hij]
    exact ⟨scale_le hb (hi h), by rw [ei]; exact scale_le hb (hi' h)⟩

theorem good (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (n : ℕ) : Good ι a b n := by
  induction n with
  | zero => exact good_zero
  | succ n ih => exact good_succ ha hb ha1 hb1 ih

/-- Playing a favoured arm attains the Bellman maximum. -/
theorem value_eq_act_of_fav (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (n : ℕ)
    {φ : ℕ → ℝ} (hφ : Monotone φ) {i : ι} {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) (hi : Fav a b i w) :
    value a b (n + 1) φ w = act a b n φ i w :=
  sub_eq_zero.1 ((good ha hb ha1 hb1 n).zero φ hφ i w hw hi)

end FeldmanBandit
