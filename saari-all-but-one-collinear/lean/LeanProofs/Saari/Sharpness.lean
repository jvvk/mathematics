import LeanProofs.Saari.RootCount
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# The count of four is attained

For `κ = 1`, `A = -3/50`, `B = -1/500` the crossing relation has exactly four non-zero solutions,
so the count alone cannot settle five bodies.
-/

open Set

namespace Saari

theorem four_solutions_occur : ∃ T : Finset ℝ, T.card = 4 ∧
    ∀ u, u ∈ T ↔ u ≠ 0 ∧ Rel 1 (-3 / 50) (-1 / 500) u := by
  classical
  set f : ℝ → ℝ := fun u ↦ |u| ^ 3 * (u - 1) * u - (-3 / 50 * u + -1 / 500) with hf
  have hc : Continuous f := by fun_prop
  have rel : ∀ u, f u = 0 → Rel 1 (-3 / 50) (-1 / 500) u := fun u h ↦ by
    unfold Rel; simp only [hf] at h; linarith
  have up : ∀ a b : ℝ, a < b → f a < 0 → 0 < f b → ∃ u ∈ Ioo a b, f u = 0 := fun a b hab h1 h2 ↦
    intermediate_value_Ioo hab.le hc.continuousOn ⟨h1, h2⟩
  have down : ∀ a b : ℝ, a < b → 0 < f a → f b < 0 → ∃ u ∈ Ioo a b, f u = 0 := fun a b hab h1 h2 ↦
    intermediate_value_Ioo' hab.le hc.continuousOn ⟨h2, h1⟩
  obtain ⟨a, ha, fa⟩ := down (-1 / 2) (-1 / 10) (by norm_num) (by norm_num [hf, abs_of_neg])
    (by norm_num [hf, abs_of_neg])
  obtain ⟨b, hb, fb⟩ := up (-1 / 10) (-1 / 100) (by norm_num) (by norm_num [hf, abs_of_neg])
    (by norm_num [hf, abs_of_neg])
  obtain ⟨c, hc', fc⟩ := down (1 / 10) (7 / 10) (by norm_num) (by norm_num [hf, abs_of_pos])
    (by norm_num [hf, abs_of_pos])
  obtain ⟨d, hd, fd⟩ := up (7 / 10) 1 (by norm_num) (by norm_num [hf, abs_of_pos])
    (by norm_num [hf])
  have hab := ha.2.trans hb.1
  have hbc : b < c := by linarith [hb.2, hc'.1]
  have hcd := hc'.2.trans hd.1
  have hT : ({a, b, c, d} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbc.ne, (hbc.trans hcd).ne⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne⟩
  refine ⟨{a, b, c, d}, hT, fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨ne_of_lt (by linarith [ha.2]), rel _ fa⟩
    · exact ⟨ne_of_lt (by linarith [hb.2]), rel _ fb⟩
    · exact ⟨ne_of_gt (by linarith [hc'.1]), rel _ fc⟩
    · exact ⟨ne_of_gt (by linarith [hd.1]), rel _ fd⟩
  · by_contra hn
    have hall : ∀ x ∈ insert u ({a, b, c, d} : Finset ℝ),
        x ≠ 0 ∧ Rel 1 (-3 / 50) (-1 / 500) x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hu
      · exact ⟨ne_of_lt (by linarith [ha.2]), rel _ fa⟩
      · exact ⟨ne_of_lt (by linarith [hb.2]), rel _ fb⟩
      · exact ⟨ne_of_gt (by linarith [hc'.1]), rel _ fc⟩
      · exact ⟨ne_of_gt (by linarith [hd.1]), rel _ fd⟩
    have := card_le_four (T := insert u ({a, b, c, d} : Finset ℝ)) (u := id)
      (fun i _ j _ h ↦ h) (fun i hi ↦ (hall i hi).1) (fun i hi ↦ (hall i hi).2)
    rw [Finset.card_insert_of_notMem hn, hT] at this
    omega

end Saari
