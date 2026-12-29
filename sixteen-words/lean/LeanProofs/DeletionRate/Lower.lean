import LeanProofs.DeletionCover

/-!
# The counting lower bound for subsequence covers

`cnt n y` is the number of binary words of length `n` containing `y` as a subsequence. Splitting off the first letter
gives the recurrence `cnt (n+1) (a :: y) = cnt n y + cnt n (a :: y)`, and by induction
`cnt n y * (1 + r) ^ |y| * (1 - r) ^ (n - |y|) ≤ 2 ^ n` for every `r ∈ [0, 1]`. A cover needs at least
`2 ^ n / max cnt` words, which is `H_lower`.
-/

namespace DeletionCover

open Finset

theorem words_zero : words 0 = {[]} := by
  ext y; simp [mem_words]

theorem words_succ (m : ℕ) :
    words (m + 1) = (univ ×ˢ words m).image (fun p : Bool × List Bool => p.1 :: p.2) := by
  ext y
  simp only [mem_words, mem_image, mem_product, mem_univ, true_and, Prod.exists]
  constructor
  · intro h
    cases y with
    | nil => simp at h
    | cons a l => exact ⟨a, l, by simpa using h, rfl⟩
  · rintro ⟨a, l, hl, rfl⟩; simp [hl]

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : List Bool → M) :
    ∑ y ∈ words (m + 1), f y = ∑ b : Bool, ∑ y ∈ words m, f (b :: y) := by
  rw [words_succ, sum_image]
  · rw [sum_product]
  · rintro ⟨a, l⟩ - ⟨a', l'⟩ - h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2

theorem sum_words_one (n : ℕ) : ∑ _y ∈ words n, (1 : ℝ) = 2 ^ n := by
  induction n with
  | zero => simp [words_zero]
  | succ n ih => rw [sum_words_succ]; simp [ih, pow_succ, mul_comm]

/-- The number of words of length `n` that contain `y` as a subsequence. -/
noncomputable def cnt (n : ℕ) (y : List Bool) : ℝ := ∑ x ∈ words n, if y.Sublist x then 1 else 0

theorem cnt_nil (n : ℕ) : cnt n [] = 2 ^ n := by
  unfold cnt; simp only [List.nil_sublist, ite_true]; exact sum_words_one n

theorem cnt_zero_cons (a : Bool) (y : List Bool) : cnt 0 (a :: y) = 0 := by
  simp [cnt, words_zero]

theorem cnt_succ_cons (n : ℕ) (a : Bool) (y : List Bool) :
    cnt (n + 1) (a :: y) = cnt n y + cnt n (a :: y) := by
  have key : ∀ x : List Bool, ∀ b : Bool, ((a :: y).Sublist (b :: x)) ↔
      (if b = a then y.Sublist x else (a :: y).Sublist x) := by
    intro x b
    split_ifs with h
    · subst h; exact List.cons_sublist_cons
    · rw [List.sublist_cons_iff]
      constructor
      · rintro (h' | ⟨r, hr, -⟩)
        · exact h'
        · exact absurd (List.cons.inj hr).1.symm h
      · exact Or.inl
  unfold cnt
  rw [sum_words_succ, Fintype.sum_bool]
  cases a <;> simp only [key] <;> simp [add_comm]

theorem cnt_eq_zero {n : ℕ} {y : List Bool} (h : n < y.length) : cnt n y = 0 := by
  unfold cnt
  apply sum_eq_zero
  intro x hx
  have : ¬ y.Sublist x := fun hs => by
    have := hs.length_le
    rw [mem_words.mp hx] at this
    omega
  simp [this]

theorem cnt_nonneg (n : ℕ) (y : List Bool) : 0 ≤ cnt n y :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The weighted count bound, by induction on `n`. -/
theorem cnt_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ∀ (n : ℕ) (y : List Bool),
    cnt n y * ((1 + r) ^ y.length * (1 - r) ^ (n - y.length)) ≤ 2 ^ n := by
  have h1r : 0 ≤ 1 - r := by linarith
  intro n
  induction n with
  | zero =>
    intro y
    cases y with
    | nil => simp [cnt_nil]
    | cons a y => simp [cnt_zero_cons]
  | succ n ih =>
    intro y
    cases y with
    | nil =>
      rw [cnt_nil]
      simp only [List.length_nil, pow_zero, one_mul, Nat.sub_zero]
      have : (1 - r) ^ (n + 1) ≤ 1 := pow_le_one₀ h1r (by linarith)
      have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
      nlinarith
    | cons a y =>
      rw [cnt_succ_cons]
      simp only [List.length_cons]
      have e1 : n + 1 - (y.length + 1) = n - y.length := by omega
      rw [e1]
      have t1 : cnt n y * ((1 + r) ^ (y.length + 1) * (1 - r) ^ (n - y.length)) ≤ 2 ^ n * (1 + r) := by
        have := ih y
        calc cnt n y * ((1 + r) ^ (y.length + 1) * (1 - r) ^ (n - y.length))
            = (cnt n y * ((1 + r) ^ y.length * (1 - r) ^ (n - y.length))) * (1 + r) := by ring
          _ ≤ 2 ^ n * (1 + r) := mul_le_mul_of_nonneg_right this (by linarith)
      have t2 : cnt n (a :: y) * ((1 + r) ^ (y.length + 1) * (1 - r) ^ (n - y.length)) ≤
          2 ^ n * (1 - r) := by
        rcases Nat.lt_or_ge n (y.length + 1) with h | h
        · rw [cnt_eq_zero (by simpa using h)]; simp only [zero_mul]; positivity
        · have := ih (a :: y)
          simp only [List.length_cons] at this
          have e2 : n - y.length = n - (y.length + 1) + 1 := by omega
          calc cnt n (a :: y) * ((1 + r) ^ (y.length + 1) * (1 - r) ^ (n - y.length))
              = (cnt n (a :: y) * ((1 + r) ^ (y.length + 1) * (1 - r) ^ (n - (y.length + 1))))
                  * (1 - r) := by rw [e2]; ring
            _ ≤ 2 ^ n * (1 - r) := mul_le_mul_of_nonneg_right this h1r
      calc (cnt n y + cnt n (a :: y)) * ((1 + r) ^ (y.length + 1) * (1 - r) ^ (n - y.length))
          ≤ 2 ^ n * (1 + r) + 2 ^ n * (1 - r) := by rw [add_mul]; exact add_le_add t1 t2
        _ = 2 ^ (n + 1) := by ring

/-- **Lower bound.** For `m ≤ n` and every `r ∈ [0, 1]`, `(1 + r) ^ m (1 - r) ^ (n - m) ≤ H(n, n - m)`. -/
theorem H_lower {n m : ℕ} (hmn : m ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r) ^ m * (1 - r) ^ (n - m) ≤ (H n (n - m) : ℝ) := by
  obtain ⟨S, hS, hU, hc⟩ := H_spec n (n - m)
  have hm' : n - (n - m) = m := by omega
  rw [hm'] at hU
  set g := (1 + r) ^ m * (1 - r) ^ (n - m) with hg
  have hcov : (2 : ℝ) ^ n ≤ ∑ y ∈ S, cnt n y := by
    rw [← sum_words_one n]
    unfold cnt
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hS x (mem_words.mp hx)
    calc (1 : ℝ) = if y.Sublist x then 1 else 0 := by simp [hyx]
      _ ≤ ∑ y ∈ S, if y.Sublist x then 1 else 0 :=
        single_le_sum (f := fun y => if y.Sublist x then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hy
  have hbound : ∀ y ∈ S, cnt n y * g ≤ 2 ^ n := by
    intro y hy
    have := cnt_mul_le hr0 hr1 n y
    rwa [hU y hy] at this
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hg0 : 0 ≤ g := by
    have : 0 ≤ 1 - r := by linarith
    rw [hg]; positivity
  have : (2 : ℝ) ^ n * g ≤ S.card * 2 ^ n := by
    calc (2 : ℝ) ^ n * g ≤ (∑ y ∈ S, cnt n y) * g :=
          mul_le_mul_of_nonneg_right hcov hg0
      _ = ∑ y ∈ S, cnt n y * g := by rw [sum_mul]
      _ ≤ ∑ _y ∈ S, (2 : ℝ) ^ n := sum_le_sum hbound
      _ = S.card * 2 ^ n := by simp
  rw [← hc]
  nlinarith

end DeletionCover
