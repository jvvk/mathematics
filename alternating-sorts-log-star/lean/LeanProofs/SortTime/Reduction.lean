import LeanProofs.SortTime.Recursion

/-! Exact interface for the missing exposure construction and probability estimates. -/
namespace SortTime
noncomputable section
open Finset

structure RectData (m n : ℕ) (c : ℝ) where
  size : ℕ
  P : Mat m n → Prop
  Q : Mat m n → Prop
  W : Fin size → Mat m n → ℝ
  a : Fin size → ℕ
  b : Fin size → ℕ
  f : ∀ i, Fin (a i) → Fin m
  g : ∀ i, Fin (b i) → Fin n
  h : ℕ
  R : Fin size → Set (Fin m)
  hf : ∀ i, Function.Injective (f i)
  hg : ∀ i, Function.Injective (g i)
  ha : ∀ i x, f i x ∉ R i
  hb : ∀ i y, h ≤ (g i y).val
  hex : ∀ i A B, (∀ x y, y.val < h ∨ x ∈ R i → A x y = B x y) → W i A = W i B
  hw : ∀ i A, 0 ≤ W i A
  hs : ∀ A, ∑ i, W i A ≤ 1
  dims : ∀ i, 0 < a i ∧ a i ≤ m ∧ Admissible (b i) (a i)
  e : ℝ
  he : 0 ≤ e
  basic : ∀ A, ¬ P A → (T A : ℝ) ≤ e
  good : ∀ A, ¬ P A → ¬ Q A → ∃ i, W i A = 1 ∧ D A ≤ D (tr (slice A (f i) (g i)))
  error : prob P * (2 * m + 2 + 2 * (logStar (n ^ 8) : ℝ)) +
    prob Q * (e + 2 * (logStar (n ^ 8) : ℝ)) ≤ penalty c m

theorem rect_step_of_data {c : ℝ} {N : ℕ}
    (data : ∀ m n, N < n → Admissible m n →
      0 < m ∧ 256 * m ≤ n ∧ Nonempty (RectData m n c)) : RectStep c N := by
  intro m n hn ha
  obtain ⟨hm, hmn, ⟨x⟩⟩ := data m n hn ha
  refine ⟨hm, hmn, fun L hL hl => ?_⟩
  have ht (A : Mat m n) : (D A : ℝ) ≤ T A + 2 * (logStar (n ^ 8) : ℝ) := by
    have h : U A ≤ T A := rows_bound A (U_mem A)
    have hd : D A ≤ T A + 2 * logStar (n ^ 8) := by unfold D; omega
    exact_mod_cast hd
  have he := x.he
  apply le_trans (recursion x.P x.Q x.W x.a x.b x.f x.g x.hf x.hg x.h x.R x.ha x.hb
    x.hex x.hw x.hs L (2 * m + 2 + 2 * (logStar (n ^ 8) : ℝ)) (x.e + 2 * (logStar (n ^ 8) : ℝ))
    hL (by positivity) (by positivity)
    (fun i => hl _ _ (x.dims i).1 (x.dims i).2.1 (x.dims i).2.2) ?_ ?_ x.good)
  · linarith [x.error]
  · intro A _
    have hb : (T A : ℝ) ≤ 2 * m + 2 := by
      exact_mod_cast (show T A ≤ 2 * m + 2 by have := T_bound A; omega)
    linarith [ht A]
  · intro A h _
    linarith [ht A, x.basic A h]

structure SquareData (n : ℕ) (c : ℝ) where
  size : ℕ
  P : Mat n n → Prop
  W : Fin size → Mat n n → ℝ
  m : Fin size → ℕ
  N : ℕ
  f : ∀ i, Fin (m i) → Fin n
  g : Fin N → Fin n
  hf : ∀ i, Function.Injective (f i)
  hg : Function.Injective g
  hex : ∀ i A B, W i (replace A (f i) g B) = W i A
  hw : ∀ i A, 0 ≤ W i A
  hs : ∀ A, ∑ i, W i A ≤ 1
  dims : ∀ i, Admissible (m i) N
  lo : Nat.log 2 n ≤ N
  hi : N ≤ n
  good : ∀ A, ¬ P A → ∃ i, W i A = 1 ∧
    T (slice A (f i) g) ≤ T A ∧ T A ≤ T (slice A (f i) g) + 1
  error : prob P * (2 * n + 2) ≤ c

def sqDev {n : ℕ} (A : Mat n n) := |(T A : ℝ) - 2 * logStar n|

theorem sqDev_bound {n : ℕ} (A : Mat n n) : sqDev A ≤ 2 * n + 2 := by
  have h1 : (T A : ℝ) ≤ 2 * n + 2 := by exact_mod_cast (by simpa using T_bound A : T A ≤ 2 * n + 2)
  have h2 : (logStar n : ℝ) ≤ n := by exact_mod_cast logStar_le n
  unfold sqDev
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (T A), Nat.cast_nonneg (α := ℝ) (logStar n)]

theorem square_average {H c : ℝ} {n : ℕ} (x : SquareData n c)
    (hH : 0 ≤ H) (hd : ∀ m N, Admissible m N → dMean m N ≤ H) :
    avg (sqDev (n := n)) ≤ 4 + H + c := by
  let Z := fun (i : Fin x.size) (A : Mat n n) => 4 + (D (slice A (x.f i) x.g) : ℝ)
  have hmean (i) : avg (fun A => x.W i A * Z i A) ≤ avg (x.W i) * (4 + H) := by
    have h := conditional_slice (x.hf i) x.hg (x.W i)
      (fun B => 4 + (D B : ℝ)) (x.hex i)
    have h1 : avg (fun A => x.W i A * Z i A) =
        avg (x.W i) * avg (fun B : Mat (x.m i) x.N => 4 + (D B : ℝ)) := by
      unfold Z avg
      rw [h, div_mul_eq_mul_div]
    rw [h1, avg_add, avg_const]
    exact mul_le_mul_of_nonneg_left (by have := hd _ _ (x.dims i); unfold dMean at this; linarith)
      (avg_nonneg _ (x.hw i))
  apply le_trans (drop_indicators sqDev x.P (fun _ => False) x.W Z (4 + H) (2 * n + 2) 0
    (by positivity) (by positivity) le_rfl x.hw (fun _ _ => by unfold Z; positivity)
    x.hs hmean (fun A _ => sqDev_bound A) (fun _ _ h => h.elim) ?_)
  · linarith [x.error]
  · intro A ha _
    obtain ⟨i, hw, ht⟩ := x.good A ha
    refine ⟨i, hw,?_⟩
    unfold Z sqDev
    linarith [square_deviation A _ x.lo x.hi ht, deviation (slice A (x.f i) x.g)]

theorem mean_abs_dev_of_data {N : ℕ} {c c' : ℝ} (hc : 0 ≤ c)
    (rect : ∀ m n, N < n → Admissible m n →
      0 < m ∧ 256 * m ≤ n ∧ Nonempty (RectData m n c))
    (sq : ∀ n, N < n → Nonempty (SquareData n c')) :
    ∃ C : ℝ, ∀ n : ℕ,
      (∑ A : Mat n n, |(T A : ℝ) - 2 * logStar n|) / 2 ^ (n * n) ≤ C := by
  obtain ⟨H, hH, hd⟩ := uniform_D hc (rect_step_of_data rect)
  refine ⟨max (2 * N + 2) (4 + H + c'), fun n => ?_⟩
  have hcard : (Fintype.card (Mat n n) : ℝ) = 2 ^ (n * n) := by simp [Mat, ← pow_mul]
  rw [← hcard]
  change avg (sqDev (n := n)) ≤ _
  by_cases hn : N < n
  · obtain ⟨x⟩ := sq n hn
    exact (square_average x hH hd).trans (le_max_right _ _)
  · refine le_trans (avg_mono (sqDev_bound (n := n))) ?_
    rw [avg_const]
    apply le_trans _ (le_max_left _ _)
    gcongr; omega

end
end SortTime
