import LeanProofs.SortTime.Reduction
import LeanProofs.SortTime.Collisions

/-! The square exposure, indexed by the set of surviving rows. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {n d N : ℕ}

def sqRows (A : Mat n n) (d : ℕ) := univ.filter fun i => ZeroOn (A i) d

def Inside (A : Mat n n) (d : ℕ) :=
  ∀ i j : Fin n, i < j → j.val < d →
    ∃ l, (∀ t ≤ i, A l t = false) ∧ A l j = true

def ColumnsOK {m N : ℕ} (B : Mat m N) :=
  Function.Injective (tr B) ∧ ∀ j, ∃ i, B i j = true

abbrev Survive (n N : ℕ) := {s : Finset (Fin n) // Admissible s.card N}

def sqMap (s : Finset (Fin n)) : Fin s.card → Fin n := s.orderEmbOfFin rfl

def sqWeight (d : ℕ) (s : Finset (Fin n)) (A : Mat n n) : ℝ :=
  if sqRows A d = s then 1 else 0

theorem sqWeight_replace (s : Finset (Fin n)) {g : Fin N → Fin n} (hg : Shift g d)
    (A : Mat n n) (B : Mat s.card N) :
    sqWeight d s (replace A (sqMap s) g B) = sqWeight d s A := by
  have he : sqRows (replace A (sqMap s) g B) d = sqRows A d := by
    ext i
    simp only [sqRows, mem_filter, mem_univ, true_and]
    unfold ZeroOn
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [replace_outside _ _ _ _ (by
      intro _ y _ hy
      have := hg y
      omega)]
  unfold sqWeight
  rw [he]

theorem sqWeight_sum {α : Type} [Fintype α] (s : α → Finset (Fin n))
    (hs : Function.Injective s) (d : ℕ) (A : Mat n n) :
    ∑ i, sqWeight d (s i) A ≤ 1 := by
  by_cases h : ∃ i, sqRows A d = s i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [sqWeight, hi]
    · intro j _ hj
      exact ite_eq_right (fun h => hj (hs (h.symm.trans hi)))
    · simp
  · push Not at h
    unfold sqWeight
    rw [sum_eq_zero (fun i _ => ite_eq_right (h i))]
    norm_num

theorem sq_success (A : Mat n n) (s : Finset (Fin n)) {g : Fin N → Fin n}
    (hg : Shift g d) (hall : n = d + N) (hs : sqRows A d = s) (hi : Inside A d)
    (hc : ColumnsOK (slice A (sqMap s) g)) :
    T (slice A (sqMap s) g) ≤ T A ∧ T A ≤ T (slice A (sqMap s) g) + 1 := by
  have hz (i) : (∃ j, sqMap s j = i) ↔ ZeroOn (A i) d := by
    change i ∈ Set.range (s.orderEmbOfFin rfl) ↔ _
    rw [range_orderEmbOfFin,← hs]
    simp [sqRows]
  let u := Fin.castLE (show s.card ≤ n by simpa using card_le_univ s)
  exact square_projection A (s.orderEmbOfFin rfl).strictMono (u := u)
    (fun i => (Nat.zero_add _).symm) hg hall hz (extend_square hz hg hall hi hc.2) hc.1

theorem bad_columns (m N : ℕ) :
    prob (fun B : Mat m N => ¬ ColumnsOK B) ≤ ((N : ℝ) ^ 2 + N) * (1 / 2) ^ m := by
  let e : Mat m N ≃ Mat N m := ⟨tr, tr, fun _ => rfl, fun _ => rfl⟩
  let P := fun B : Mat N m => ¬ Function.Injective B
  let Q := fun B : Mat N m => ∃ i, B i = fun _ => false
  have he : prob (fun B : Mat m N => P (tr B) ∨ Q (tr B)) =
      prob (fun B => P B ∨ Q B) := by
    unfold prob avg
    rw [Fintype.card_congr e]
    exact congrArg (fun r : ℝ => r / Fintype.card (Mat N m)) (Fintype.sum_equiv e _ _ (fun _ => rfl))
  refine le_trans (prob_mono (Q := fun B : Mat m N => P (tr B) ∨ Q (tr B)) ?_) ?_
  · intro B h
    by_cases hh : Function.Injective (tr B)
    · right
      have h1 : ¬ ∀ j, ∃ i, B i j = true := fun hc => h ⟨hh, hc⟩
      push Not at h1
      obtain ⟨j, hj⟩ := h1
      exact ⟨j, funext fun i => Bool.eq_false_iff.mpr (hj i)⟩
    · exact Or.inl hh
  · rw [he, add_mul]
    exact (union_two P Q).trans (add_le_add
      (duplicate_keys (m := N) (id : Fin m → Fin m) Function.injective_id)
      (zero_key (m := N) (id : Fin m → Fin m) Function.injective_id))

def sqFail (d : ℕ) (g : Fin N → Fin n) (A : Mat n n) : Prop :=
  ¬ ∃ s : Survive n N, sqRows A d = s.val ∧ Inside A d ∧ ColumnsOK (slice A (sqMap s.val) g)

theorem square_data {g : Fin N → Fin n} (hg : Shift g d) (hall : n = d + N)
    (hlo : Nat.log 2 n ≤ N) {c L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ m, Admissible m N → ((N : ℝ) ^ 2 + N) * (1 / 2) ^ m ≤ L)
    (hc : (L + prob (fun A : Mat n n => ¬ Admissible (sqRows A d).card N) +
      prob (fun A : Mat n n => ¬ Inside A d)) * (2 * n + 2) ≤ c) :
    Nonempty (SquareData n c) := by
  let e := (Fintype.equivFin (Survive n N)).symm
  let s := fun i => (e i).val
  have hs : Function.Injective s := fun _ _ h => e.injective (Subtype.ext h)
  have hw (i A) : 0 ≤ sqWeight d (s i) A := by unfold sqWeight; split <;> norm_num
  let Z := fun i (A : Mat n n) => ind (fun B => ¬ ColumnsOK B) (slice A (sqMap (s i)) g)
  have hm (i) : avg (fun A => sqWeight d (s i) A * Z i A) ≤ avg (sqWeight d (s i)) * L := by
    have hq := conditional_slice ((s i).orderEmbOfFin rfl).injective hg.mono.injective
      (sqWeight d (s i)) (ind (fun B => ¬ ColumnsOK B)) (sqWeight_replace (s i) hg)
    have hh : avg (fun A => sqWeight d (s i) A * Z i A) =
        avg (sqWeight d (s i)) * prob (fun B : Mat (s i).card N => ¬ ColumnsOK B) := by
      unfold avg prob
      rw [div_mul_eq_mul_div]
      exact congrArg (fun t : ℝ => t / Fintype.card (Mat n n)) hq
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((bad_columns _ _).trans (hl _ (e i).property))
      (avg_nonneg _ (hw i))
  refine ⟨⟨_, sqFail d g, fun i => sqWeight d (s i), fun i => (s i).card, N,
    fun i => sqMap (s i), g, fun i => ((s i).orderEmbOfFin rfl).injective, hg.mono.injective,
    fun i => sqWeight_replace _ hg, hw, sqWeight_sum s hs d, fun i => (e i).property,
    hlo, by omega,?_,?_⟩⟩
  · intro A h
    obtain ⟨t, ht, hi, hb⟩ := not_not.mp h
    obtain ⟨i, rfl⟩ := e.surjective t
    refine ⟨i,?_, sq_success A (s i) hg hall ht hi hb⟩
    exact ite_eq_left ht
  · apply le_trans _ hc
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hb (A) : ind (sqFail d g) A ≤ 1 := by unfold ind; split <;> norm_num
    have hh := drop_indicators (ind (sqFail d g))
      (fun A => ¬ Admissible (sqRows A d).card N) (fun A => ¬ Inside A d)
      (fun i => sqWeight d (s i)) Z L 1 1 hL zero_le_one zero_le_one hw
      (fun _ _ => by unfold Z ind; split <;> norm_num) (sqWeight_sum s hs d) hm
      (fun A _ => hb A) (fun A _ _ => hb A) (by
        intro A h1 h2
        let t : Survive n N := ⟨sqRows A d, not_not.mp h1⟩
        obtain ⟨i, hi⟩ := e.surjective t
        have ht : sqRows A d = s i := congrArg Subtype.val hi.symm
        refine ⟨i, ite_eq_left ht, ?_⟩
        unfold Z ind
        split
        · next h3 =>
            have h4 : ¬ ColumnsOK (slice A (sqMap (s i)) g) :=
              fun h => h3 ⟨e i, ht, not_not.mp h2, h⟩
            rw [ite_eq_left h4]
        · split <;> norm_num)
    rw [mul_one, mul_one] at hh
    exact hh

end
end SortTime
