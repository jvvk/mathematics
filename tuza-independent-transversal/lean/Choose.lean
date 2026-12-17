import Core
import Colour
import MarkCount
import Pay
import Gain
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
private theorem sub_sum [Fintype E] (P : E → Prop) (f : E → ℕ) :
    ∑ e : {e // P e}, f e.1 = ∑ e, if P e then f e else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f, Finset.sum_filter]

variable [Fintype V] [Fintype E] [Fintype C]

theorem choose_set (sp : Sparse G) (hp : Best G p) (loc : Local G) :
    ∃ T : V → Bool, num (D G p) + num (inside G p T) ≤
      ∑ x, if T x = true then degD G p x else 0 := by
  obtain ⟨c, hc⟩ := colour sp hp loc (Finset.univ : Finset V)
  have hH : ∑ v, (if decide (Heavy G p v) = true then (1:ℕ) else 0) = num (Heavy G p) := by
    rw [num_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp [ind]
  have h1 : ∑ e : {e // B G p e}, (if c (G.a e.1) = c (G.b e.1) then (1:ℕ) else 0)
      = num (bad G p Finset.univ c) := by
    refine Eq.trans (sub_sum (B G p) (fun e => if c (G.a e) = c (G.b e) then (1:ℕ) else 0)) ?_
    rw [num_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold ind bad
    by_cases h : B G p e <;> simp [h]
  have hm : marks G p Finset.univ = num (Mark G p) := by
    simp [marks, num]
  have hcol : ∑ e : {e // B G p e}, (if c (G.a e.1) = c (G.b e.1) then (1:ℕ) else 0)
      ≤ ∑ v, if decide (Heavy G p v) = true then (1:ℕ) else 0 := by
    rw [h1, hH]
    have := mark_count sp hp loc
    omega
  have hdeg : ∑ e : {e // B G p e}, ((if decide (Heavy G p (G.a e.1)) = true then (1:ℕ) else 0)
          + (if decide (Heavy G p (G.b e.1)) = true then (1:ℕ) else 0))
      ≤ ∑ v, if decide (Heavy G p v) = true then (1:ℕ) else 0 := by
    refine Eq.trans_le (sub_sum (B G p) (fun e => (if decide (Heavy G p (G.a e)) = true then (1:ℕ) else 0)
          + (if decide (Heavy G p (G.b e)) = true then (1:ℕ) else 0))) ?_
    have e1 : ∑ e, (if B G p e then ((if decide (Heavy G p (G.a e)) = true then (1:ℕ) else 0)
          + (if decide (Heavy G p (G.b e)) = true then (1:ℕ) else 0)) else 0)
        = ∑ e, (ind (B G p e ∧ Heavy G p (G.a e)) + ind (B G p e ∧ Heavy G p (G.b e))) := by
      apply Finset.sum_congr rfl
      intro e _
      unfold ind
      by_cases h : B G p e <;> simp [h]
    rw [e1, sum_ends G (B G p) (Heavy G p)]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : Heavy G p x
    · have hd : 2 ≤ degD G p x := h
      have hb : degB G p x ≤ 1 := by
        have := db_sum sp hp loc x (by omega)
        omega
      simp [h]
      exact hb
    · simp [h]
  have hW : ∑ v, degD G p v = 2 * num (D G p) := double G (D G p)
  obtain ⟨T, hT⟩ := Gain.exists_T (E := {e // B G p e}) (fun e => G.a e.1) (fun e => G.b e.1)
    (degD G p) (fun v => decide (Heavy G p v)) c (num (D G p))
    (fun v h => show Heavy G p v from of_decide_eq_true h) hcol hdeg hW
  refine ⟨T, ?_⟩
  have h3 : Gain.internalCount (fun e : {e // B G p e} => G.a e.1) (fun e => G.b e.1) T
      = num (inside G p T) := by
    unfold Gain.internalCount
    refine Eq.trans (sub_sum (B G p) (fun e => if T (G.a e) = true ∧ T (G.b e) = true then (1:ℕ) else 0)) ?_
    rw [num_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold ind inside
    by_cases h : B G p e <;> simp [h]
  rw [h3] at hT
  exact hT

end TC
