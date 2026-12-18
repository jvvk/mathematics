import LeanProofs.DigraphPlacementTwoQuestions

/-!
# Digraph placement, one blue vertex: the dyadic numbers that occur

The numbers in Theorem 3 of `digraph-placement-two-questions` are integers and the dyadics
`-a + 2^{-(j+1)}`. `DNum` names them, `DNum.game` gives their canonical forms, and `game_le_iff`
shows that the order of games agrees with the order of their rational values. This replaces the
general theory of numbers (simplest-number theorem, canonical forms) for the values that occur.
-/

namespace DigraphPlacement

open SGame

/-- The integer `n` as a game: `intG n` for `n ≥ 0`, `negInt` for `n < 0`. -/
def intZ : ℤ → SGame
  | Int.ofNat n => intG n
  | Int.negSucc n => negInt (n + 1)

lemma intZ_natCast (n : ℕ) : intZ (n : ℤ) = intG n := rfl

lemma intZ_neg_natCast (n : ℕ) : intZ (-(n : ℤ)) = negInt n := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- The numbers that occur: integers, and `half a j = -a + 2^{-(j+1)}`. -/
inductive DNum
  | int : ℤ → DNum
  | half : ℕ → ℕ → DNum
  deriving DecidableEq

namespace DNum

/-- The rational value. -/
def val : DNum → ℚ
  | int n => n
  | half a j => -(a : ℚ) + ((2 : ℚ) ^ (j + 1))⁻¹

@[simp] lemma val_int (n : ℤ) : val (int n) = n := rfl

/-- Canonical forms: `n = {n-1 | }`, `-n = { | -(n-1)}`,
`-a + 1/2 = {-a | -a+1}`, `-a + 2^{-(j+2)} = {-a | -a + 2^{-(j+1)}}`. -/
def game : DNum → SGame
  | int n => intZ n
  | half a 0 => mk [intZ (-(a : ℤ))] [intZ (-(a : ℤ) + 1)]
  | half a (j + 1) => mk [intZ (-(a : ℤ))] [game (half a j)]

def opsL : DNum → List DNum
  | int n => if 0 < n then [int (n - 1)] else []
  | half a _ => [int (-(a : ℤ))]

def opsR : DNum → List DNum
  | int n => if n < 0 then [int (n + 1)] else []
  | half a 0 => [int (-(a : ℤ) + 1)]
  | half a (j + 1) => [half a j]

/-- A size that options decrease. -/
def size : DNum → ℕ
  | int n => n.natAbs
  | half a j => a + j + 2

lemma left_game (x : DNum) : (game x).left = (opsL x).map game := by
  rcases x with n | ⟨a, j⟩
  · rcases n with n | n
    · cases n with
      | zero => simp [game, opsL, intZ, intG, zero]
      | succ n =>
        have h0 : (0 : ℤ) < Int.ofNat (n + 1) := by simp
        have h : Int.ofNat (n + 1) - 1 = Int.ofNat n := by simp
        simp only [game, opsL, h0, ite_true, List.map_cons, List.map_nil, h]
        rfl
    · have : ¬ (0 : ℤ) < Int.negSucc n := by simp [Int.negSucc_lt_zero, not_lt.2 (Int.negSucc_lt_zero n).le]
      simp [game, opsL, this, intZ, negInt]
  · cases j <;> simp [game, opsL]

lemma right_game (x : DNum) : (game x).right = (opsR x).map game := by
  rcases x with n | ⟨a, j⟩
  · rcases n with n | n
    · have : ¬ Int.ofNat n < 0 := by simp
      simp [game, opsR, this, intZ]
    · have : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      have h : Int.negSucc n + 1 = -(n : ℤ) := by rw [Int.negSucc_eq]; ring
      simp only [opsR, this, ite_true, List.map_cons, List.map_nil, h]
      rw [show (int (Int.negSucc n)).game = negInt (n + 1) by simp [game, intZ], game,
        intZ_neg_natCast]; rfl
  · cases j <;> simp [game, opsR]

lemma size_opsL {x y : DNum} (h : y ∈ opsL x) : size y < size x := by
  rcases x with n | ⟨a, j⟩
  · simp only [opsL] at h
    split_ifs at h with hn
    · simp only [List.mem_singleton] at h; subst h; simp only [size]; omega
    · simp at h
  · simp only [opsL, List.mem_singleton] at h; subst h; simp only [size]; omega

lemma size_opsR {x y : DNum} (h : y ∈ opsR x) : size y < size x := by
  rcases x with n | ⟨a, j⟩
  · simp only [opsR] at h
    split_ifs at h with hn
    · simp only [List.mem_singleton] at h; subst h; simp only [size]; omega
    · simp at h
  · cases j with
    | zero => simp only [opsR, List.mem_singleton] at h; subst h; simp only [size]; omega
    | succ j => simp only [opsR, List.mem_singleton] at h; subst h; simp only [size]; omega

/-! ### Powers of two -/

lemma inv_pow_pos (j : ℕ) : 0 < ((2 : ℚ) ^ (j + 1))⁻¹ := by positivity

lemma inv_pow_le_half (j : ℕ) : ((2 : ℚ) ^ (j + 1))⁻¹ ≤ 1 / 2 := by
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  calc (2 : ℚ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma inv_pow_lt_one (j : ℕ) : ((2 : ℚ) ^ (j + 1))⁻¹ < 1 :=
  lt_of_le_of_lt (inv_pow_le_half j) (by norm_num)

lemma inv_pow_anti {i j : ℕ} (h : i ≤ j) : ((2 : ℚ) ^ (j + 1))⁻¹ ≤ ((2 : ℚ) ^ (i + 1))⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

lemma inv_pow_succ (j : ℕ) : ((2 : ℚ) ^ (j + 1 + 1))⁻¹ = ((2 : ℚ) ^ (j + 1))⁻¹ / 2 := by
  rw [pow_succ, mul_inv, div_eq_mul_inv]

lemma lt_of_inv_pow_lt {i j : ℕ} (h : ((2 : ℚ) ^ (j + 1))⁻¹ < ((2 : ℚ) ^ (i + 1))⁻¹) : i < j := by
  by_contra hc
  exact absurd (inv_pow_anti (show j ≤ i by omega)) (not_le.2 h)

lemma inv_pow_injective {i j : ℕ} (h : ((2 : ℚ) ^ (j + 1))⁻¹ = ((2 : ℚ) ^ (i + 1))⁻¹) : i = j := by
  have h' : (2 : ℚ) ^ (j + 1) = 2 ^ (i + 1) := inv_injective h
  have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h' : 2 ^ (j + 1) = 2 ^ (i + 1))
  omega

/-! ### Values -/

lemma val_half_gt (a j : ℕ) : -(a : ℚ) < val (half a j) := by
  simp only [val]; linarith [inv_pow_pos j]

lemma val_half_lt (a j : ℕ) : val (half a j) < -(a : ℚ) + 1 := by
  simp only [val]; linarith [inv_pow_lt_one j]

/-- Left options are below, right options above. -/
lemma val_opsL_lt {x y : DNum} (h : y ∈ opsL x) : val y < val x := by
  rcases x with n | ⟨a, j⟩
  · simp only [opsL] at h
    split_ifs at h with hn
    · simp only [List.mem_singleton] at h; subst h; simp [val]
    · simp at h
  · simp only [opsL, List.mem_singleton] at h; subst h
    simpa [val] using val_half_gt a j

lemma val_lt_opsR {x y : DNum} (h : y ∈ opsR x) : val x < val y := by
  rcases x with n | ⟨a, j⟩
  · simp only [opsR] at h
    split_ifs at h with hn
    · simp only [List.mem_singleton] at h; subst h; simp [val]
    · simp at h
  · cases j with
    | zero =>
      simp only [opsR, List.mem_singleton] at h; subst h
      have := val_half_lt a 0
      simpa [val] using this
    | succ j =>
      simp only [opsR, List.mem_singleton] at h; subst h
      simp only [val, inv_pow_succ]
      linarith [inv_pow_pos j]

/-- The comparison criterion for these numbers (the arithmetic behind `game_le_iff`). -/
lemma crit (x y : DNum) :
    val x ≤ val y ↔ (∀ a ∈ opsL x, val a < val y) ∧ (∀ b ∈ opsR y, val x < val b) := by
  constructor
  · intro h
    exact ⟨fun a ha => lt_of_lt_of_le (val_opsL_lt ha) h,
      fun b hb => lt_of_le_of_lt h (val_lt_opsR hb)⟩
  · rintro ⟨hL, hR⟩
    by_contra hlt
    push Not at hlt
    rcases x with n | ⟨a, j⟩ <;> rcases y with m | ⟨a', j'⟩
    · -- int n, int m with m < n
      have hmn : m < n := by simpa [val] using hlt
      by_cases hn : 0 < n
      · have := hL (int (n - 1)) (by simp [opsL, hn])
        simp only [val] at this
        have : n - 1 < m := by exact_mod_cast this
        omega
      · have hm : m < 0 := by omega
        have := hR (int (m + 1)) (by simp [opsR, hm])
        simp only [val] at this
        have : n < m + 1 := by exact_mod_cast this
        omega
    · -- int n, half a' j'
      have h1 := val_half_gt a' j'
      have hn : -(a' : ℤ) < n := by
        have : -(a' : ℚ) < n := lt_trans h1 hlt
        exact_mod_cast this
      cases j' with
      | zero =>
        have := hR (int (-(a' : ℤ) + 1)) (by simp [opsR])
        simp only [val] at this
        have : (n : ℚ) < -(a' : ℚ) + 1 := by exact_mod_cast this
        have : n < -(a' : ℤ) + 1 := by exact_mod_cast this
        omega
      | succ j' =>
        have := hR (half a' j') (by simp [opsR])
        have h2 := val_half_lt a' j'
        have : (n : ℚ) < -(a' : ℚ) + 1 := lt_trans this h2
        have : n < -(a' : ℤ) + 1 := by exact_mod_cast this
        omega
    · -- half a j, int m
      have h2 := val_half_lt a j
      have hm : m < -(a : ℤ) + 1 := by
        have : (m : ℚ) < -(a : ℚ) + 1 := lt_trans (by simpa [val] using hlt) h2
        exact_mod_cast this
      have := hL (int (-(a : ℤ))) (by simp [opsL])
      simp only [val] at this
      have : -(a : ℤ) < m := by exact_mod_cast this
      omega
    · -- half a j, half a' j'
      have hy1 := val_half_gt a' j'
      have hy2 := val_half_lt a' j'
      have hx1 := val_half_gt a j
      have hx2 := val_half_lt a j
      rcases lt_trichotomy a a' with haa | rfl | haa
      · have := hL (int (-(a : ℤ))) (by simp [opsL])
        simp only [val] at this
        push_cast at this
        have : (a : ℚ) + 1 ≤ a' := by exact_mod_cast haa
        linarith [inv_pow_lt_one j']
      · have hj : j < j' := by
          apply lt_of_inv_pow_lt
          simp only [val] at hlt; linarith
        obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
        have := hR (half a j'') (by simp [opsR])
        simp only [val] at this
        have := inv_pow_anti (show j ≤ j'' by omega)
        linarith
      · have : (a' : ℚ) + 1 ≤ a := by exact_mod_cast haa
        linarith

/-- **The order embedding**: `x ≤ y` as games iff `val x ≤ val y`. -/
theorem game_le_iff (x y : DNum) : le (game x) (game y) ↔ val x ≤ val y := by
  rw [le_iff, left_game, right_game, crit]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have h1 : ∀ a ∈ opsL x, (¬ le (game y) (game a) ↔ val a < val y) := fun a ha => by
    have := size_opsL ha
    rw [game_le_iff y a, not_le]
  have h2 : ∀ b ∈ opsR y, (¬ le (game b) (game x) ↔ val x < val b) := fun b hb => by
    have := size_opsR hb
    rw [game_le_iff b x, not_le]
  exact and_congr (forall₂_congr h1) (forall₂_congr h2)
termination_by size x + size y

theorem game_equiv_iff (x y : DNum) : SGame.Equiv (game x) (game y) ↔ val x = val y := by
  rw [SGame.Equiv, game_le_iff, game_le_iff, le_antisymm_iff]

end DNum

lemma negInt_eq_game (a : ℕ) : negInt a = DNum.game (DNum.int (-(a : ℤ))) := by
  rw [DNum.game, intZ_neg_natCast]

end DigraphPlacement
