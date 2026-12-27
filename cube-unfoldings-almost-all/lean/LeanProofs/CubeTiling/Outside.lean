import LeanProofs.CubeTiling.Palette

/-!
# Proposition 10.2: labelling the outside cells

`Orderly` lists the conditions on the cells (given by integer vectors over the variables) and on the
order of the variables: an early list, a short list of copied variables, and `J` batches.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

variable {ι W : Type} [Fintype ι] [Fintype W]

/-- The variables assigned before the batch `j`. -/
def upTo (E Cp : List ι) (b : ℕ → Finset ι) (j : ℕ) : Finset ι :=
  E.toFinset ∪ Cp.toFinset ∪ (range j).biUnion b

structure Orderly (N : ℕ) (c : W → ι → ℤ) (s : W × W → ℤ) (CG : Finset (W × W)) (E Cp : List ι)
    (b : ℕ → Finset ι) (J K0 K1 : ℕ) (θ β : ℝ) : Prop where
  coef : ∀ w i, |c w i| ≤ 6
  sgn : ∀ p, |s p| ≤ 1
  cgs : (#CG : ℝ) ≤ K0 * N
  inj : Function.Injective c
  ne : ∀ w, c w ≠ 0
  nodup : (E ++ Cp).Nodup
  early : ∀ l1 i l2, E = l1 ++ i :: l2 → (#(grp c l1.toFinset i) : ℝ) ≤ log N ∧
    12 * (#(prs c l1.toFinset i) : ℝ) + 6 * #(grp c l1.toFinset i) * #(placed c l1.toFinset) +
      2 * (N : ℝ) ^ (15 / 16 : ℝ) ≤ θ ^ #(grp c l1.toFinset i) * N
  few : (#(placed c E.toFinset) : ℝ) ≤ θ * N
  copied : ∀ l1 i l2, Cp = l1 ++ i :: l2 → #(grp c (E.toFinset ∪ l1.toFinset) i) ≤ K0 ∧
    #(prs c (E.toFinset ∪ l1.toFinset) i) ≤ K1
  copied_few : (#(placed c (E.toFinset ∪ Cp.toFinset)) : ℝ) ≤ #(placed c E.toFinset) + K0 * log N
  batch : ∀ j < J, BatchOK c s CG (upTo E Cp b j) (b j) K0 K1
  late : ∀ j < J, ∀ A', upTo E Cp b j ⊆ A' → A' ⊆ upTo E Cp b j ∪ b j → ∀ i ∈ b j, i ∉ A' →
    #(grp c A' i) ≤ K0 ∧ #(prs c A' i) ≤ K1
  all : upTo E Cp b J = univ
  few_eq : (#(univ.filter fun q : CG × CG => dd c s CG q = 0) : ℝ) ≤ β * N ^ 2

theorem upTo_succ (E Cp : List ι) (b : ℕ → Finset ι) (j : ℕ) :
    upTo E Cp b (j + 1) = upTo E Cp b j ∪ b j := by
  unfold upTo
  rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm (b j), ← Finset.union_assoc]

theorem outside_num (K0 K1 J : ℕ) {θ ξ ω β C : ℝ} (hθ : 0 < θ) (hξ : 0 < ξ) (hω : 0 < ω) (hβ : 0 < β) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 < N ∧ 2 * (N : ℝ) ^ (-(1 / 8) : ℝ) ≤ ω ∧
      2 * (N : ℝ) ^ (-(1 / 8) : ℝ) * N ≤ (N : ℝ) ^ (15 / 16 : ℝ) ∧ (2 * K0 : ℝ) ≤ log N ∧
      K0 * log N ≤ ξ * N ∧
      12 * K1 + 6 * K0 * (K0 * log N) + 2 * (N : ℝ) ^ (15 / 16 : ℝ) ≤ θ ^ K0 * N ∧
      β / 2 * N ^ 2 + 48 * (K0 ^ 2 * N ^ 2) / (N : ℝ) ^ (15 / 16 : ℝ) + J * (C * N) ≤ β * N ^ 2 := by
  have t1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 8) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 16) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t2' : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-(15 / 16) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t3 : Filter.Tendsto (fun N : ℕ => log N / N) Filter.atTop (nhds 0) := by
    exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have t4 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have t5 : Filter.Tendsto (fun N : ℕ => log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u1 : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) Filter.atTop (nhds 0) := by
    simpa using t1.const_mul 2
  have u2 : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (-(1 / 16) : ℝ)) Filter.atTop (nhds 0) := by
    simpa using t2.const_mul 2
  have u3 : Filter.Tendsto (fun N : ℕ => K0 * (log N / N)) Filter.atTop (nhds 0) := by
    simpa using t3.const_mul (K0 : ℝ)
  have u4 : Filter.Tendsto (fun N : ℕ => 12 * K1 * ((1 : ℝ) / N) + 6 * K0 * K0 * (log N / N) +
      2 * (N : ℝ) ^ (-(1 / 16) : ℝ)) Filter.atTop (nhds 0) := by
    simpa using ((t4.const_mul (12 * K1 : ℝ)).add (t3.const_mul (6 * K0 * K0 : ℝ))).add u2
  have u5 : Filter.Tendsto (fun N : ℕ => 48 * K0 ^ 2 * (N : ℝ) ^ (-(15 / 16) : ℝ) +
      J * C * ((1 : ℝ) / N)) Filter.atTop (nhds 0) := by
    simpa using (t2'.const_mul (48 * K0 ^ 2 : ℝ)).add (t4.const_mul (J * C : ℝ))
  obtain ⟨N0, h⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop 0).and
    ((u1.eventually (gt_mem_nhds hω)).and ((u2.eventually (gt_mem_nhds one_pos)).and
      ((t5.eventually_ge_atTop (2 * K0 : ℝ)).and ((u3.eventually (gt_mem_nhds hξ)).and
        ((u4.eventually (gt_mem_nhds (pow_pos hθ K0))).and
          (u5.eventually (gt_mem_nhds (half_pos hβ)))))))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h N hN
  have hp : (0 : ℝ) < N := by exact_mod_cast h0
  have e1 : (N : ℝ) ^ (-(1 / 8) : ℝ) * N = (N : ℝ) ^ (-(1 / 16) : ℝ) * (N : ℝ) ^ (15 / 16 : ℝ) := by
    rw [← rpow_add_one hp.ne', ← rpow_add hp]; norm_num
  have e2 : (N : ℝ) ^ (15 / 16 : ℝ) = (N : ℝ) ^ (-(1 / 16) : ℝ) * N := by
    rw [← rpow_add_one hp.ne']; norm_num
  have e3 : ((N : ℝ) ^ (15 / 16 : ℝ))⁻¹ = (N : ℝ) ^ (-(15 / 16) : ℝ) := (rpow_neg hp.le _).symm
  have hb : (0 : ℝ) < (N : ℝ) ^ (15 / 16 : ℝ) := by positivity
  refine ⟨h0, h1.le, ?_, h3, ?_, ?_, ?_⟩
  · rw [mul_assoc, e1, ← mul_assoc]; nlinarith
  · have : K0 * log N = K0 * (log N / N) * N := by field_simp
    rw [this]; gcongr
  · have : 12 * K1 + 6 * K0 * (K0 * log N) + 2 * (N : ℝ) ^ (15 / 16 : ℝ) =
        (12 * K1 * ((1 : ℝ) / N) + 6 * K0 * K0 * (log N / N) + 2 * (N : ℝ) ^ (-(1 / 16) : ℝ)) * N := by
      rw [e2]; field_simp
    rw [this]; gcongr
  · have : β / 2 * N ^ 2 + 48 * (K0 ^ 2 * N ^ 2) / (N : ℝ) ^ (15 / 16 : ℝ) + J * (C * N) =
        (β / 2 + (48 * K0 ^ 2 * (N : ℝ) ^ (-(15 / 16) : ℝ) + J * C * ((1 : ℝ) / N))) * N ^ 2 := by
      rw [div_eq_mul_inv _ ((N : ℝ) ^ (15 / 16 : ℝ)), e3]; field_simp; ring
    rw [this]; gcongr; linarith

end CubeTiling
