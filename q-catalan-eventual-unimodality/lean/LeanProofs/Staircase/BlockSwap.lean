import Mathlib
import LeanProofs.Staircase.Swap

/-!
# Lemma `lem:swap` for Dyck words (CF2)

Dyck words of semilength `n` are `ω : Fin (2n) → Bool` (`true` = up step) with `n` up steps and every prefix sum
`P ω i ≥ 0`. Their area is `J ω = n² - W ω`, `W ω = ∑_{k : ω k} (k + 1)` (as in `ProductLaw.area_eq`).

Block `[a, a + 2L)` is swapped by the index involution `pi a L` exchanging its two halves. Swapping changes `W`
by `L (u₁ - u₂)`, where `u₁, u₂` count the up steps in the two halves, so `J` changes by `L (u₂ - u₁)`. A block is
*swappable* if the swapped word has nonnegative prefix sums inside the block. With `σ` = swap if swappable and
the identity otherwise, the abstract bound `Swap.swap_bound` gives, for disjoint blocks `a_b = 2Lb`, `b < m`,
`2Lm ≤ 2n`:
  `‖∑_{Dyck} e^{iθJ}‖ ≤ ∑_{Dyck} ∏_{b < m} |cos (θ w_b / 2)|`,  `w_b = L (u₂ - u₁)` if swappable, `0` otherwise.
-/

open Finset Complex

namespace Staircase.BlockSwap

open Classical

/-! ## The index involution -/

/-- Exchange the halves `[a, a+L)` and `[a+L, a+2L)`. -/
def pi (a L k : ℕ) : ℕ :=
  if a ≤ k ∧ k < a + L then k + L else if a + L ≤ k ∧ k < a + 2 * L then k - L else k

lemma pi_invol (a L k : ℕ) : pi a L (pi a L k) = k := by
  unfold pi; split_ifs <;> omega

lemma pi_lt {a L N : ℕ} (h : a + 2 * L ≤ N) {k : ℕ} (hk : k < N) : pi a L k < N := by
  unfold pi; split_ifs <;> omega

lemma pi_out {a L k : ℕ} (h : k < a ∨ a + 2 * L ≤ k) : pi a L k = k := by
  unfold pi; split_ifs <;> omega

/-- The involution as a permutation of `Fin N`. -/
def e {a L N : ℕ} (h : a + 2 * L ≤ N) : Fin N ≃ Fin N where
  toFun k := ⟨pi a L k, pi_lt h k.2⟩
  invFun k := ⟨pi a L k, pi_lt h k.2⟩
  left_inv k := by ext; simp [pi_invol]
  right_inv k := by ext; simp [pi_invol]

variable {N : ℕ}

/-- The swapped word. -/
def sw (a L : ℕ) (ω : Fin N → Bool) : Fin N → Bool :=
  fun k => if hk : pi a L k < N then ω ⟨pi a L k, hk⟩ else ω k

lemma sw_eq {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) (k : Fin N) : sw a L ω k = ω (e h k) := by
  simp [sw, e, pi_lt h k.2]

lemma sw_out {a L : ℕ} (ω : Fin N → Bool) (k : Fin N) (hk : (k : ℕ) < a ∨ a + 2 * L ≤ k) :
    sw a L ω k = ω k := by
  have := pi_out hk
  simp [sw, this]

lemma sw_sw {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) : sw a L (sw a L ω) = ω := by
  funext k; rw [sw_eq h, sw_eq h]; congr 1; ext; simp [e, pi_invol]

lemma sw_comm {a a' L : ℕ} (h : a + 2 * L ≤ N) (h' : a' + 2 * L ≤ N)
    (hd : a + 2 * L ≤ a' ∨ a' + 2 * L ≤ a) (ω : Fin N → Bool) : sw a L (sw a' L ω) = sw a' L (sw a L ω) := by
  funext k
  rw [sw_eq h, sw_eq h', sw_eq h', sw_eq h]
  congr 1; ext; simp only [e, Equiv.coe_fn_mk]
  unfold pi; split_ifs <;> omega

/-! ## Statistics -/

def X (x : Bool) : ℤ := if x then 1 else -1

/-- Prefix sum of the first `i` steps. -/
def P (ω : Fin N → Bool) (i : ℕ) : ℤ := ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < i), X (ω k)

def ups (ω : Fin N → Bool) : ℕ := (univ.filter (fun k => ω k = true)).card

def W (ω : Fin N → Bool) : ℤ := ∑ k : Fin N, if ω k then ((k : ℤ) + 1) else 0

/-- Up steps of `ω` in `[lo, hi)`. -/
def cntUp (ω : Fin N → Bool) (lo hi : ℕ) : ℤ :=
  ∑ k : Fin N, if ω k ∧ lo ≤ (k : ℕ) ∧ (k : ℕ) < hi then 1 else 0

/-- Dyck words of semilength `n`. -/
noncomputable def Dyck (n : ℕ) : Finset (Fin (2 * n) → Bool) :=
  univ.filter (fun ω => ups ω = n ∧ ∀ i, 0 ≤ P ω i)

/-- Area. -/
def J (n : ℕ) (ω : Fin (2 * n) → Bool) : ℤ := (n : ℤ) ^ 2 - W ω

/-! ## Effect of a swap -/

lemma sum_sw {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) (F : Bool → ℕ → ℤ) :
    ∑ k : Fin N, F (sw a L ω k) k = ∑ k : Fin N, F (ω k) (pi a L k) := by
  simp_rw [sw_eq h]
  rw [← (e h).sum_comp (fun k => F (ω (e h k)) k)]
  refine sum_congr rfl fun k _ => ?_
  have : e h (e h k) = k := (e h).apply_symm_apply k
  simp only [this]; rfl

lemma ups_sw {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) : ups (sw a L ω) = ups ω := by
  have := sum_sw h ω (fun x _ => if x then 1 else 0)
  unfold ups
  have h1 : ∀ ω' : Fin N → Bool, ((univ.filter (fun k => ω' k = true)).card : ℤ) =
      ∑ k : Fin N, if ω' k then 1 else 0 := by
    intro ω'; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
  exact_mod_cast (h1 (sw a L ω)).trans (this.trans (h1 ω).symm)

lemma W_sw {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) :
    W (sw a L ω) = W ω + L * (cntUp ω a (a + L) - cntUp ω (a + L) (a + 2 * L)) := by
  have hs := sum_sw h ω (fun x k => if x then ((k : ℤ) + 1) else 0)
  unfold W; rw [hs]
  unfold cntUp
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hk := k.2
  unfold pi
  by_cases hw : ω k <;> simp only [hw] <;> split_ifs <;> simp_all <;> omega

lemma P_sw {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) {i : ℕ} (hi : i ≤ a ∨ a + 2 * L ≤ i) :
    P (sw a L ω) i = P ω i := by
  unfold P
  simp_rw [sw_eq h]
  refine Finset.sum_nbij' (e h) (e h) (fun k hk => ?_) (fun k hk => ?_) (fun k _ => ?_) (fun k _ => ?_)
    (fun k _ => rfl)
  · simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk] at hk ⊢
    unfold pi; split_ifs <;> omega
  · simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk] at hk ⊢
    unfold pi; split_ifs <;> omega
  · exact (e h).symm_apply_apply k
  · exact (e h).apply_symm_apply k

lemma cntUp_sw {a L : ℕ} (ω : Fin N → Bool) {lo hi : ℕ} (hd : hi ≤ a ∨ a + 2 * L ≤ lo) :
    cntUp (sw a L ω) lo hi = cntUp ω lo hi := by
  unfold cntUp
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : lo ≤ (k : ℕ) ∧ (k : ℕ) < hi
  · rw [sw_out ω k (by omega)]
  · simp [hk]

/-! ## Swappable blocks and the involution `σ` -/

/-- The swapped word has nonnegative prefix sums inside the block. -/
def Swappable (a L : ℕ) (ω : Fin N → Bool) : Prop := ∀ i, a < i → i < a + 2 * L → 0 ≤ P (sw a L ω) i

noncomputable def σ (a L : ℕ) (ω : Fin N → Bool) : Fin N → Bool := if Swappable a L ω then sw a L ω else ω

/-- The area change. -/
noncomputable def w (a L : ℕ) (ω : Fin N → Bool) : ℤ :=
  if Swappable a L ω then L * (cntUp ω (a + L) (a + 2 * L) - cntUp ω a (a + L)) else 0

lemma swappable_of_nonneg {a L : ℕ} (h : a + 2 * L ≤ N) (ω : Fin N → Bool) (hω : ∀ i, 0 ≤ P ω i) :
    Swappable a L (sw a L ω) := by
  intro i _ _; rw [sw_sw h]; exact hω i

lemma swappable_sw_other {a a' L : ℕ} (h : a + 2 * L ≤ N) (h' : a' + 2 * L ≤ N)
    (hd : a + 2 * L ≤ a' ∨ a' + 2 * L ≤ a) (ω : Fin N → Bool) :
    Swappable a L (sw a' L ω) ↔ Swappable a L ω := by
  unfold Swappable
  refine forall_congr' fun i => imp_congr_right fun hi1 => imp_congr_right fun hi2 => ?_
  rw [sw_comm h h' hd, P_sw h' _ (by omega)]

lemma swappable_σ_other {a a' L : ℕ} (h : a + 2 * L ≤ N) (h' : a' + 2 * L ≤ N)
    (hd : a + 2 * L ≤ a' ∨ a' + 2 * L ≤ a) (ω : Fin N → Bool) :
    Swappable a L (σ a' L ω) ↔ Swappable a L ω := by
  unfold σ; split_ifs
  · exact swappable_sw_other h h' hd ω
  · exact Iff.rfl

lemma cntUp_σ {a L : ℕ} (ω : Fin N → Bool) {lo hi : ℕ} (hd : hi ≤ a ∨ a + 2 * L ≤ lo) :
    cntUp (σ a L ω) lo hi = cntUp ω lo hi := by
  unfold σ; split_ifs
  · exact cntUp_sw ω hd
  · rfl

lemma w_σ_other {a a' L : ℕ} (h : a + 2 * L ≤ N) (h' : a' + 2 * L ≤ N)
    (hd : a + 2 * L ≤ a' ∨ a' + 2 * L ≤ a) (ω : Fin N → Bool) : w a L (σ a' L ω) = w a L ω := by
  unfold w
  rw [if_congr (swappable_σ_other h h' hd ω) rfl rfl, cntUp_σ ω (by omega), cntUp_σ ω (by omega)]

variable {n : ℕ}

lemma σ_mem {a L : ℕ} (h : a + 2 * L ≤ 2 * n) {ω : Fin (2 * n) → Bool} (hω : ω ∈ Dyck n) :
    σ a L ω ∈ Dyck n ∧ σ a L (σ a L ω) = ω := by
  simp only [Dyck, mem_filter, mem_univ, true_and] at hω ⊢
  unfold σ
  by_cases hs : Swappable a L ω
  · rw [if_pos hs, if_pos (swappable_of_nonneg h ω hω.2), sw_sw h]
    refine ⟨⟨by rw [ups_sw h]; exact hω.1, fun i => ?_⟩, rfl⟩
    by_cases hi : a < i ∧ i < a + 2 * L
    · exact hs i hi.1 hi.2
    · rw [P_sw h ω (by omega)]; exact hω.2 i
  · rw [if_neg hs, if_neg hs]; exact ⟨hω, rfl⟩

lemma J_σ {a L : ℕ} (h : a + 2 * L ≤ 2 * n) (ω : Fin (2 * n) → Bool) :
    J n (σ a L ω) = J n ω + w a L ω := by
  unfold σ w J
  split_ifs
  · rw [W_sw h]; ring
  · ring

/-- **CF2.** The swap bound for Dyck words, blocks `[2Lb, 2Lb + 2L)`, `b < m`. -/
theorem dyck_swap_bound (n L m : ℕ) (hm : 2 * L * m ≤ 2 * n) (θ : ℝ) :
    ‖∑ ω ∈ Dyck n, Complex.exp ((θ * J n ω : ℝ) * I)‖ ≤
      ∑ ω ∈ Dyck n, ∏ b ∈ range m, |Real.cos (θ * w (2 * L * b) L ω / 2)| := by
  have hle : ∀ b ∈ range m, 2 * L * b + 2 * L ≤ 2 * n := by
    intro b hb
    have : b + 1 ≤ m := mem_range.1 hb
    nlinarith
  refine Swap.swap_bound (Dyck n) (J n) (fun b => σ (2 * L * b) L) (fun b => w (2 * L * b) L) θ (range m)
    (fun b hb ω hω => σ_mem (hle b hb) hω) (fun b hb ω _ => J_σ (hle b hb) ω) ?_
  intro b hb b' hb' hne ω _
  apply w_σ_other (hle b' hb') (hle b hb)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left; nlinarith
  · right; nlinarith

end Staircase.BlockSwap
