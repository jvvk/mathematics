import LeanProofs.SortTime.Permanence
/-! Last changes and the contract stopping time. -/
namespace SortTime
noncomputable section
variable {m n : ℕ}

theorem row_unchanged {A : Mat m n} : rowSort A = A ↔ Holds A m := by
  constructor
  · intro he i _
    have h := sorted A
    rw [he] at h
    exact DFunLike.congr_fun (Tuple.sort_eq_refl_iff_monotone.mpr h) i
  · intro h
    funext i
    exact congrArg A (h i i.isLt)

theorem col_unchanged {A : Mat m n} : colSort A = A ↔ Holds (tr A) n :=
  ⟨fun h => row_unchanged.mp (congrArg tr h), fun h => congrArg tr (row_unchanged.mpr h)⟩

theorem row_idem (A : Mat m n) : rowSort (rowSort A) = rowSort A :=
  row_unchanged.mpr fun i _ =>
    DFunLike.congr_fun (Tuple.sort_eq_refl_iff_monotone.mpr (sorted A)) i

theorem col_idem (A : Mat m n) : colSort (colSort A) = colSort A :=
  congrArg tr (row_idem (tr A))

theorem stop_R (A : Mat m n) (k : ℕ) : Fixed (R A k) ↔ C A k = R A k := by
  rw [C_eq, R_eq]
  exact ⟨fun h => h.2, fun h => ⟨row_idem _, h⟩⟩

theorem stop_C (A : Mat m n) (k : ℕ) : Fixed (C A k) ↔ R A (k + 1) = C A k := by
  rw [R_next, C_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, col_idem _⟩⟩

theorem stop_iff (A : Mat m n) {t : ℕ} (ht : 1 ≤ t) :
    Fixed (seq A t) ↔ seq A (t + 1) = seq A t := by
  by_cases h : t % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    exact stop_R A k
  · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 2 := ⟨t / 2 - 1, by omega⟩
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega]
    exact stop_C A k

theorem fixed_bound (A : Mat m n) :
    ∃ t, 1 ≤ t ∧ Fixed (seq A t) ∧ t ≤ 2 * min m n + 2 := by
  by_cases h : m ≤ n
  · refine ⟨2 * m + 2, by omega, (stop_C A m).mpr ?_, by omega⟩
    rw [R_next, row_unchanged]
    exact fun i hi => row_permanence A m i (by omega)
  · by_cases hn : n = 0
    · refine ⟨1, le_rfl, (stop_R A 0).mpr ?_, by omega⟩
      rw [C_eq, col_unchanged]
      intro i hi; omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      refine ⟨2 * (k + 1) + 1, by omega, (stop_R A (k + 1)).mpr ?_, by omega⟩
      rw [C_eq, col_unchanged]
      exact col_permanence A k

theorem T_spec (A : Mat m n) : 1 ≤ T A ∧ Fixed (seq A (T A)) := by
  obtain ⟨t, ht, hf, _⟩ := fixed_bound A
  exact Nat.sInf_mem (s := {s | 1 ≤ s ∧ Fixed (seq A s)}) ⟨t, ht, hf⟩

theorem T_le {A : Mat m n} {t : ℕ} (ht : 1 ≤ t) (hf : Fixed (seq A t)) : T A ≤ t :=
  Nat.sInf_le (s := {s | 1 ≤ s ∧ Fixed (seq A s)}) ⟨ht, hf⟩

theorem T_bound (A : Mat m n) : T A ≤ 2 * min m n + 2 := by
  obtain ⟨_, ht, hf, hb⟩ := fixed_bound A
  exact (T_le ht hf).trans hb

theorem first_unchanged (A : Mat m n) {t : ℕ} (ht : 1 ≤ t) :
    seq A (t + 1) = seq A t ↔ T A ≤ t := by
  rw [← stop_iff A ht]
  refine ⟨T_le ht, fun h => ?_⟩
  induction t, h using Nat.le_induction with
  | base => exact (T_spec A).2
  | succ t h ih =>
    have h1 := (T_spec A).1.trans h
    have hf := ih h1
    rwa [(stop_iff A h1).mp hf]

def width (n : ℕ) := Nat.nthRoot 4 (n ^ 3)
def Rows (A : Mat m n) : Set ℕ :=
  {t | t = 1 ∨ ∃ k, t = 2 * k + 1 ∧ rowSort (seq A (2 * k)) ≠ seq A (2 * k)}
def Cols (A : Mat m n) : Set ℕ :=
  {t | t = 0 ∨ ∃ k, t = 2 * k + 2 ∧ ¬ Holds (tr (R A k)) (width n)}
def U (A : Mat m n) := sSup (Rows A)
def V (A : Mat m n) := sSup (Cols A)

theorem rows_bound (A : Mat m n) : T A ∈ upperBounds (Rows A) := by
  rintro _ (rfl|⟨k, rfl, h⟩)
  · exact (T_spec A).1
  by_contra! hlt
  have ht := (T_spec A).1
  have he : R A k = seq A (2 * k) := (first_unchanged A (t := 2 * k) (by omega)).mpr (by omega)
  exact h ((R_eq A k).symm.trans he)

theorem cols_bound (A : Mat m n) : T A ∈ upperBounds (Cols A) := by
  rintro _ (rfl|⟨k, rfl, h⟩)
  · omega
  by_contra! hlt
  have he : C A k = R A k := (first_unchanged A (t := 2 * k + 1) (by omega)).mpr (by omega)
  rw [C_eq, col_unchanged] at he
  exact h (fun i _ => he i i.isLt)

theorem U_mem (A : Mat m n) : U A ∈ Rows A :=
  Nat.sSup_mem (s := Rows A) ⟨1, Or.inl rfl⟩ ⟨T A, rows_bound A⟩

theorem V_mem (A : Mat m n) : V A ∈ Cols A :=
  Nat.sSup_mem (s := Cols A) ⟨0, Or.inl rfl⟩ ⟨T A, cols_bound A⟩

theorem le_U {A : Mat m n} {t : ℕ} (h : t ∈ Rows A) : t ≤ U A :=
  le_csSup ⟨T A, rows_bound A⟩ h

theorem le_V {A : Mat m n} {t : ℕ} (h : t ∈ Cols A) : t ≤ V A :=
  le_csSup ⟨T A, cols_bound A⟩ h

theorem U_odd (A : Mat m n) : ∃ k, U A = 2 * k + 1 := by
  rcases U_mem A with h|⟨k, h, _⟩
  · exact ⟨0, h⟩
  · exact ⟨k, h⟩

theorem V_le_T_le_U (A : Mat m n) : V A ≤ T A ∧ T A ≤ U A + 1 := by
  refine ⟨cols_bound A (V_mem A), ?_⟩
  obtain ⟨k, hk⟩ := U_odd A
  rw [hk]
  apply T_le (by omega)
  apply (stop_C A k).mpr
  rw [R_eq]
  by_contra h
  have := le_U (A := A) (t := 2 * (k + 1) + 1) (Or.inr ⟨k + 1, rfl, by
    rw [Nat.mul_add, Nat.mul_one] at *
    exact h⟩)
  omega

end
end SortTime
