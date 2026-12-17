import Orbit84
import Chi84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem l84_act_inv (g : G n) (A : Sub n) : act g (act g⁻¹ A) = A := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem l84_act_inv' (g : G n) (A : Sub n) : act g⁻¹ (act g A) = A := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem l84_adj {A C : Sub n} (h : A.card = C.card) : (C \ A).card = (A \ C).card := by
  have h1 := Finset.card_sdiff_add_card_inter A C
  have h2 := Finset.card_sdiff_add_card_inter C A
  rw [Finset.inter_comm] at h2
  omega

theorem l84_base {k : ℕ} {A : Sub n} (hA : A ∈ sets n k) (g : G n)
    (hne : (A \ act g⁻¹ A).card ≠ 1) :
    ∃ x : ℚ, ∀ h, Row A g h = x * chi k h := by
  rcases Nat.lt_trichotomy (A \ act g⁻¹ A).card 1 with hlt | heq | hgt
  · have h0 : (A \ act g⁻¹ A) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : A ⊆ act g⁻¹ A := Finset.sdiff_eq_empty_iff_subset.mp h0
    have heqA : A = act g⁻¹ A :=
      Finset.eq_of_subset_of_card_le hsub (act_card g⁻¹ A).le
    have hs1 : Stable A g⁻¹ := heqA.symm
    have hs : Stable A g := (stab_inv A g).mp hs1
    refine ⟨valS A g * (fact n / (n.choose k : ℚ)), fun h => ?_⟩
    have e := row_left hs 1 h
    rw [mul_one, row_id hA h] at e
    rw [e]; ring
  · exact absurd heq hne
  · exact ⟨0, fun h => by rw [row_zero hgt h]; simp⟩

theorem l84_span {k : ℕ} {A B : Sub n} {t : G n} (hA : A ∈ sets n k) (hB : B ∈ sets n k)
    (ht : (B \ act t⁻¹ B).card = 1) (g : G n) :
    ∃ x y : ℚ, ∀ h, Row A g h = x * chi k h + y * Row B t h := by
  by_cases hne : (A \ act g⁻¹ A).card = 1
  · have hcard : A.card = B.card := by
      have a := mem_sets.mp hA
      have b := mem_sets.mp hB
      omega
    have h2 : (act g⁻¹ A \ A).card = 1 := by
      have := l84_adj (A := A) (C := act g⁻¹ A) (act_card g⁻¹ A).symm
      omega
    have h4 : (act t⁻¹ B \ B).card = 1 := by
      have := l84_adj (A := B) (C := act t⁻¹ B) (act_card t⁻¹ B).symm
      omega
    obtain ⟨u, hu1, hu2⟩ := trans_adj hcard hne h2 ht h4
    have hc : (cg u g)⁻¹ = u * g⁻¹ * u⁻¹ := by simp [cg, mul_assoc]
    have hB' : act u⁻¹ B = A := by
      rw [← hu1]; exact l84_act_inv' u A
    have hinv : act (cg u g)⁻¹ B = act t⁻¹ B := by
      rw [hc, act_mul, act_mul, hB']; exact hu2
    have hp : Stable B (cg u g * t⁻¹) := by
      show act (cg u g * t⁻¹) B = B
      rw [act_mul, ← hinv]; exact l84_act_inv _ B
    refine ⟨0, valS B (cg u g * t⁻¹), fun h => ?_⟩
    have e := row_left hp t h
    rw [inv_mul_cancel_right] at e
    have r := row_cg A g h u
    rw [hu1] at r
    rw [← r, e]; ring
  · obtain ⟨x, hx⟩ := l84_base hA g hne
    exact ⟨x, 0, fun h => by rw [hx h]; ring⟩

theorem ker_rank {k : ℕ} (_hp : 0 < k) (_hk : k < n) :
  ∃ b : G n → ℚ, ∀ g : G n, Span2 (chi k) b (ker k g) := by
  by_cases hex : ∃ B ∈ sets n k, ∃ t : G n, (B \ act t⁻¹ B).card = 1
  · obtain ⟨B, hB, t, ht⟩ := hex
    refine ⟨Row B t, fun g => ?_⟩
    unfold Span2
    have key : ∀ A ∈ sets n k, ∃ x y : ℚ, ∀ h, Row A g h = x * chi k h + y * Row B t h :=
      fun A hA => l84_span hA hB ht g
    choose! x y hxy using key
    refine ⟨∑ A ∈ sets n k, x A, ∑ A ∈ sets n k, y A, fun h => ?_⟩
    rw [row_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun A hA => hxy A hA h)
  · refine ⟨0, fun g => ?_⟩
    unfold Span2
    have key : ∀ A ∈ sets n k, ∃ x : ℚ, ∀ h, Row A g h = x * chi k h :=
      fun A hA => l84_base hA g (fun h1 => hex ⟨A, hA, g, h1⟩)
    choose! x hx using key
    refine ⟨∑ A ∈ sets n k, x A, 0, fun h => ?_⟩
    simp only [Pi.zero_apply, mul_zero, add_zero]
    rw [row_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun A hA => hx A hA h)

end Long
