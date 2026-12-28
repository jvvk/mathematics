import LeanProofs.FeldmanBandit.Main

/-!
# The Nouiehed-Ross conjecture for every number of arms

Strategies are arbitrary functions of the past; probabilities are explicit sums over the `2 ^ n`
win/loss sequences.
-/

open Finset

namespace FeldmanBandit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A (deterministic) strategy: the next arm as a function of the arms played and their results,
oldest first. -/
abbrev Strategy (ι : Type*) := List (ι × Bool) → ι

/-- Probability, when `h` is the `a`-arm, that strategy `π` with past `H` sees the results `ω`. -/
def prob (a b : ℝ) (h : ι) (π : Strategy ι) : (n : ℕ) → (Fin n → Bool) → List (ι × Bool) → ℝ
  | 0, _, _ => 1
  | n + 1, ω, H =>
    (if ω 0 then (if h = π H then a else b) else 1 - (if h = π H then a else b))
      * prob a b h π n (Fin.tail ω) (H ++ [(π H, ω 0)])

/-- Number of wins in a result sequence. -/
def wins {n : ℕ} (ω : Fin n → Bool) : ℕ := #{t | ω t = true}

/-- Expected utility of the number of wins in `n` further plays when `h` is the `a`-arm. -/
def expect (a b : ℝ) (h : ι) (π : Strategy ι) (n : ℕ) (φ : ℕ → ℝ) (H : List (ι × Bool)) : ℝ :=
  ∑ ω : Fin n → Bool, prob a b h π n ω H * φ (wins ω)

/-- Unnormalised posterior weights after the past `H`: prior times likelihood. -/
def posterior (a b : ℝ) (w : ι → ℝ) (H : List (ι × Bool)) (h : ι) : ℝ :=
  w h * (H.map fun x ↦ if x.2 then (if h = x.1 then a else b)
    else 1 - (if h = x.1 then a else b)).prod

/-- `π` is myopic for the prior `w`: it always plays an arm with the largest posterior probability
of being a good arm, i.e. of being the `a`-arm if `a > b`, of not being it if `a < b`. -/
def Myopic (a b : ℝ) (w : ι → ℝ) (π : Strategy ι) : Prop :=
  ∀ H h, (a - b) * posterior a b w H h ≤ (a - b) * posterior a b w H (π H)

omit [Fintype ι] in
lemma posterior_snoc (a b : ℝ) (w : ι → ℝ) (H : List (ι × Bool)) (i : ι) (r : Bool) :
    posterior a b w (H ++ [(i, r)]) =
      if r then play a b i (posterior a b w H) else play (1 - a) (1 - b) i (posterior a b w H) := by
  funext h
  cases r <;> by_cases e : h = i <;> simp [posterior, play, e] <;> ring

omit [Fintype ι] in
lemma posterior_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    {w : ι → ℝ} (hw : ∀ h, 0 ≤ w h) (H : List (ι × Bool)) (h : ι) : 0 ≤ posterior a b w H h := by
  refine mul_nonneg (hw h) (List.prod_nonneg ?_)
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> linarith

lemma wins_cons {n : ℕ} (r : Bool) (ω : Fin n → Bool) :
    wins (Fin.cons r ω : Fin (n + 1) → Bool) = (if r then 1 else 0) + wins ω := by
  simp only [wins, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype ι] in
lemma expect_succ (a b : ℝ) (h : ι) (π : Strategy ι) (n : ℕ) (φ : ℕ → ℝ) (H : List (ι × Bool)) :
    expect a b h π (n + 1) φ H =
      (if h = π H then a else b) * expect a b h π n (fun x ↦ φ (x + 1)) (H ++ [(π H, true)])
      + (1 - if h = π H then a else b) * expect a b h π n φ (H ++ [(π H, false)]) := by
  unfold expect
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, prob, wins_cons, mul_sum, mul_assoc, add_comm]

variable [Nonempty ι] {a b : ℝ}

omit [Nonempty ι] in
lemma sum_expect_succ (w : ι → ℝ) (π : Strategy ι) (n : ℕ) (φ : ℕ → ℝ) (H : List (ι × Bool)) :
    ∑ h, posterior a b w H h * expect a b h π (n + 1) φ H =
      ∑ h, posterior a b w (H ++ [(π H, true)]) h
          * expect a b h π n (fun x ↦ φ (x + 1)) (H ++ [(π H, true)])
      + ∑ h, posterior a b w (H ++ [(π H, false)]) h
          * expect a b h π n φ (H ++ [(π H, false)]) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [expect_succ, posterior_snoc, posterior_snoc]
  by_cases e : h = π H <;> simp [play, e] <;> ring

lemma sum_expect_le (w : ι → ℝ) (π : Strategy ι) (n : ℕ) : ∀ (φ : ℕ → ℝ) (H : List (ι × Bool)),
    ∑ h, posterior a b w H h * expect a b h π n φ H ≤ value a b n φ (posterior a b w H) := by
  induction n with
  | zero => intro φ H; simp [expect, prob, wins, value, ← sum_mul, mul_comm]
  | succ n ih =>
    intro φ H
    rw [sum_expect_succ]
    refine le_trans (add_le_add (ih _ _) (ih _ _)) ?_
    rw [posterior_snoc, posterior_snoc]
    exact act_le_value n φ (π H) (posterior a b w H)

lemma sum_expect_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) {w : ι → ℝ}
    (hw : ∀ h, 0 ≤ w h) {π : Strategy ι} (hπ : Myopic a b w π) (n : ℕ) :
    ∀ (φ : ℕ → ℝ), Monotone φ → ∀ H : List (ι × Bool),
    ∑ h, posterior a b w H h * expect a b h π n φ H = value a b n φ (posterior a b w H) := by
  induction n with
  | zero => intro φ _ H; simp [expect, prob, wins, value, ← sum_mul, mul_comm]
  | succ n ih =>
    intro φ hφ H
    have hf : Fav a b (π H) (posterior a b w H) := fun h ↦ by linarith [hπ H h]
    rw [sum_expect_succ, ih _ (fun x y hxy ↦ hφ (Nat.add_le_add_right hxy 1)), ih _ hφ,
      posterior_snoc, posterior_snoc,
      value_eq_act_of_fav ha hb ha1 hb1 n hφ (posterior_nonneg ha hb ha1 hb1 hw H) hf]
    rfl

/-- **Theorem.** For any number of arms, any prior `w`, any nondecreasing utility `φ` of the number
of wins and any horizon `n`, a myopic strategy `π` does at least as well as every strategy `ρ`. -/
theorem myopic_optimal (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) {w : ι → ℝ}
    (hw : ∀ h, 0 ≤ w h) {π : Strategy ι} (hπ : Myopic a b w π) (ρ : Strategy ι) (n : ℕ)
    {φ : ℕ → ℝ} (hφ : Monotone φ) :
    ∑ h, w h * expect a b h ρ n φ [] ≤ ∑ h, w h * expect a b h π n φ [] := by
  have e : posterior a b w [] = w := by funext h; simp [posterior]
  have h1 := sum_expect_le (a := a) (b := b) w ρ n φ []
  have h2 := sum_expect_eq ha hb ha1 hb1 hw hπ n φ hφ []
  rw [e] at h1 h2
  exact h1.trans h2.ge

/-- Probability of at least `k` wins in `n` plays, for prior probabilities `w`. -/
def probAtLeast (a b : ℝ) (w : ι → ℝ) (π : Strategy ι) (n k : ℕ) : ℝ :=
  ∑ h, w h * ∑ ω : Fin n → Bool with k ≤ wins ω, prob a b h π n ω []

/-- **The Nouiehed-Ross conjecture**, for every number of arms: a myopic strategy maximises the
probability of at least `k` wins in the first `n` plays, for all `k` and `n`. -/
theorem nouiehed_ross (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) {w : ι → ℝ}
    (hw : ∀ h, 0 ≤ w h) {π : Strategy ι} (hπ : Myopic a b w π) (ρ : Strategy ι) (n k : ℕ) :
    probAtLeast a b w ρ n k ≤ probAtLeast a b w π n k := by
  have hφ : Monotone fun x : ℕ ↦ if k ≤ x then (1 : ℝ) else 0 := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans hxy) h2 | norm_num
  have := myopic_optimal ha hb ha1 hb1 hw hπ ρ n hφ
  simpa [probAtLeast, expect, sum_filter] using this

/-- A myopic strategy exists, so the theorem is not vacuous. -/
theorem exists_myopic (a b : ℝ) (w : ι → ℝ) : ∃ π : Strategy ι, Myopic a b w π :=
  ⟨fun H ↦ (exists_fav a b (posterior a b w H)).choose,
    fun H ↦ (exists_fav a b (posterior a b w H)).choose_spec⟩

omit [Fintype ι] [Nonempty ι] in
/-- Sanity check: `prob` is a probability distribution on result sequences. -/
theorem sum_prob (h : ι) (π : Strategy ι) (n : ℕ) :
    ∀ H, ∑ ω : Fin n → Bool, prob a b h π n ω H = 1 := by
  have key : ∀ n H, expect a b h π n (fun _ ↦ 1) H = 1 := by
    intro n
    induction n with
    | zero => intro H; simp [expect, prob]
    | succ n ih => intro H; rw [expect_succ, ih, ih]; ring
  intro H; simpa [expect] using key n H

end FeldmanBandit

