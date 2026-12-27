import LeanProofs.CubeTiling.BatchFull
import LeanProofs.CubeTiling.RandomReg
import LeanProofs.CubeTiling.Extension

/-!
# Palettes, and the unused slots
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Colour
open scoped Classical

/-- Regularity of density `r'` is regularity of every density near `r'`. -/
theorem Reg.change {M : ℕ} [NeZero M] {R : ZMod M → ℝ} {r r' ω ε : ℝ} (h : Reg R r' ω) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) (hε : ω + 8 * |r' - r| ≤ ε) : Reg R r ε where
  zero_one := h.zero_one
  symm := h.symm
  prod S hS ha := by
    have h1 := h.prod S hS ha
    have h2 : ∀ n : ℕ, |r' ^ n - r ^ n| ≤ n * |r' - r| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show r' ^ (n + 1) - r ^ (n + 1) = r' * (r' ^ n - r ^ n) + r ^ n * (r' - r) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr0', abs_of_nonneg (pow_nonneg hr0 n)]
        have h3 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
        push_cast
        nlinarith [abs_nonneg (r' - r), abs_nonneg (r' ^ n - r ^ n)]
    have h3 := abs_sub_le (avg fun z => ∏ a ∈ S, R ((a.1 : ZMod M) * z + a.2)) (r' ^ #S) (r ^ #S)
    have h4 : ((#S : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hS
    have h5 := h2 #S
    nlinarith [abs_nonneg (r' - r)]
  fourier χ hχ := (h.fourier χ hχ).trans (by
    gcongr; linarith [abs_nonneg (r' - r)])

variable {κ : Type} [Fintype κ]

/-- The positions with a given colour. -/
def cls {N : ℕ} [NeZero N] (χ : ZMod N → κ) (k : κ) : Finset (ZMod N) := univ.filter fun z => χ z = k

theorem mem_cls {N : ℕ} [NeZero N] {χ : ZMod N → κ} {k : κ} {z : ZMod N} : z ∈ cls χ k ↔ χ z = k := by
  simp [cls]

theorem palette [Nonempty κ] {ω : ℝ} (hω : 0 < ω) : ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N →
    ∀ (p : Law κ) (free : κ), ∃ χ : ZMod N → κ,
      (∀ k, Spread (cls χ k) (p.mass k) (2 * (N : ℝ) ^ (-(1 / 8) : ℝ)) ⌊log N⌋₊) ∧
        Reg (slotSet {free} χ) (p.mass free) ω := by
  obtain ⟨N1, h1⟩ := lists_good (Col := κ) (C := κ) (η := 1 / 4) (by norm_num)
  obtain ⟨N2, h2⟩ := reg_good hω (η := 1 / 4) (by norm_num)
  refine ⟨max N1 N2, fun N _ hN p free => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcp : ∀ k, classProb p {k} = p.mass k := fun k => by simp [classProb]
  obtain ⟨χ, h3, h4⟩ : ∃ χ : ZMod N → κ, (∀ k, ∀ l : ℕ, 0 < l → (l : ℝ) ≤ log N →
        ∀ x : Fin l → Fin 13 × ZMod N, Function.Injective x → (∀ i, slope (x i).1 ≠ 0) →
          |(#(univ.filter fun z => ∀ i, χ (ev (x i) z) ∈ ({k} : Finset κ)) : ℝ) -
            classProb p {k} ^ l * N| ≤ 2 * (N : ℝ) ^ (7 / 8 : ℝ)) ∧
        Reg (slotSet {free} χ) (classProb p {free}) ω := by
    refine exists_of_prob (product fun _ : ZMod N => p) ?_
    refine lt_of_le_of_lt ((prob_mono _ fun χ h => ?_).trans (prob_or _ _ _)) (lt_of_le_of_lt
      (add_le_add (h1 N ((le_max_left _ _).trans hN) p fun k => {k})
        (h2 N ((le_max_right _ _).trans hN) p {free})) (by norm_num))
    exact not_and_or.1 h
  refine ⟨χ, fun k S hS hs => ?_, by rwa [hcp] at h4⟩
  have hpow : 2 * (N : ℝ) ^ (-(1 / 8) : ℝ) * N = 2 * (N : ℝ) ^ (7 / 8 : ℝ) := by
    rw [mul_assoc, ← rpow_add_one hNp.ne']; norm_num
  rw [hpow]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.notMem_empty, false_imp_iff, implies_true, Finset.filter_true, Finset.card_univ,
      ZMod.card, Finset.card_empty, pow_zero, one_mul, sub_self, abs_zero]
    positivity
  have h5 := h3 k #S (Finset.card_pos.2 hne) ((Nat.cast_le.2 hS).trans
    (Nat.floor_le (log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)))))
    (fun i => (S.equivFin.symm i).1) (fun i j h => by simpa using Subtype.ext h)
    (fun i => hs _ (S.equivFin.symm i).2)
  rw [hcp] at h5
  have h6 : (univ.filter fun s => ∀ a ∈ S, ev a s ∈ cls χ k) =
      univ.filter fun z => ∀ i, χ (ev (S.equivFin.symm i).1 z) ∈ ({k} : Finset κ) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_cls, Finset.mem_singleton]
    constructor
    · exact fun h i => h _ (S.equivFin.symm i).2
    · intro h a ha
      have := h (S.equivFin ⟨a, ha⟩)
      simpa using this
  rw [h6]; exact h5

section Unused
variable {N : ℕ} [NeZero N]

/-- The representatives of the slots whose position is not in `U`. -/
def unused (U : Finset (ZMod N)) : Finset (ZMod (2 * N)) :=
  univ.filter fun h => rep h = h ∧ posn h ∉ U

theorem posn_rep (z : ZMod (2 * N)) : posn (rep z) = posn z := posn_same.2 (rep_or z)

theorem rep_eq_of_posn {z w : ZMod (2 * N)} (h : posn z = posn w) : rep z = rep w := by
  rcases posn_same.1 h with rfl | rfl
  · rfl
  · exact rep_reflect w

theorem rep_rep' (z : ZMod (2 * N)) : rep (rep z) = rep z := rep_eq_of_posn (posn_rep z)

theorem rep_mem_unused {U : Finset (ZMod N)} {z : ZMod (2 * N)} : rep z ∈ unused U ↔ posn z ∉ U := by
  simp [unused, rep_rep', posn_rep]

theorem unused_card (U : Finset (ZMod N)) : #(unused U) + #U = N := by
  have h1 : #(unused U) = #(univ \ U) := by
    refine Finset.card_nbij posn (fun h hh => ?_) (fun a ha b hb hab => ?_) (fun j hj => ?_)
    · have hh' := (mem_filter.1 (Finset.mem_coe.1 hh)).2.2; simpa using hh'
    · simp only [unused, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      rw [← ha.1, ← hb.1]; exact rep_eq_of_posn hab
    · refine ⟨rep (dbl N j), ?_, by rw [posn_rep, posn_dbl]⟩
      have : posn (dbl N j) ∉ U := by rw [posn_dbl]; simpa using hj
      exact rep_mem_unused.2 this
  rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U), Finset.card_univ, ZMod.card]

/-- The set of unused slots is close to the set of free slots. -/
theorem unused_close {χ : ZMod N → κ} {free : κ} {U : Finset (ZMod N)}
    (hU : Disjoint (cls χ free) U) :
    ∑ z, |slotSet {free} χ z - ind (unused U) z| ≤ 4 * ((N : ℝ) - #U - #(cls χ free)) := by
  have h1 : ∀ z : ZMod (2 * N), |slotSet {free} χ z - ind (unused U) z| =
      if posn z ∈ univ \ (cls χ free ∪ U) then 1 else 0 := by
    intro z
    by_cases h2 : posn z ∈ cls χ free
    · have h3 := Finset.disjoint_left.1 hU h2
      rw [ind_of_mem (rep_mem_unused.2 h3), slotSet, if_pos (by simpa using mem_cls.1 h2)]
      simp [h2]
    · rw [slotSet, if_neg (by simpa using fun h => h2 (mem_cls.2 h))]
      by_cases h3 : posn z ∈ U
      · rw [ind_of_notMem fun h => rep_mem_unused.1 h h3]; simp [h3]
      · rw [ind_of_mem (rep_mem_unused.2 h3)]; simp [h2, h3]
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (univ.filter fun z : ZMod (2 * N) => posn z ∈ univ \ (cls χ free ∪ U)) ⊆
      (univ \ (cls χ free ∪ U)).biUnion fun q => univ.filter fun z => posn z = q := by
    intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
    exact mem_biUnion.2 ⟨_, hz, by simp⟩
  have h3 := (Finset.card_le_card h2).trans (Finset.card_biUnion_le_card_mul _ _ 4 fun q _ => by
    simpa using posn_card (N := N) (a := 1) (b := 0) (Or.inl rfl) q)
  have h4 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cls χ free ∪ U))
  rw [Finset.card_union_of_disjoint hU, Finset.card_univ, ZMod.card] at h4
  have h3' : (#(univ.filter fun z : ZMod (2 * N) => posn z ∈ univ \ (cls χ free ∪ U)) : ℝ) ≤
    #(univ \ (cls χ free ∪ U)) * 4 := by exact_mod_cast h3
  have h4' : (#(univ \ (cls χ free ∪ U)) : ℝ) + (#(cls χ free) + #U) = N := by exact_mod_cast h4
  linarith

end Unused
end CubeTiling
