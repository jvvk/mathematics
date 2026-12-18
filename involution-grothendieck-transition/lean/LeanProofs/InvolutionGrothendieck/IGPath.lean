import Mathlib
import LeanProofs.InvolutionGrothendieck.IGCore

open IGF

namespace IG

/-! Path-lemma selection (combinatorial layer only).

Scope: this file proves only the selection step of rule (1)-(4). From the
assumption that some usable ascent exists, it shows that the rule picks one
of four cases (adjacent, left, right, mid). It also gives a reduction
`path_of_cases` that takes the per-case goodness statements as hypotheses.
It does not prove existence of usable ascents or goodness of the selected
step. -/

/-- usable ascent: strict ascent at d such that y does not preserve {d,d+1}. -/
def UsableAsc (y : Inv) (d : ℕ) : Prop :=
  ev y d < ev y (d + 1) ∧
  ¬ (ev y d = d ∧ ev y (d + 1) = d + 1) ∧
  ¬ (ev y d = d + 1 ∧ ev y (d + 1) = d)

/-- step at d is adjacent to the marked orbit (j,k). -/
def Meets (d j k : ℕ) : Prop := d = j ∨ d = k ∨ d + 1 = j ∨ d + 1 = k

/-- Outcome of rule (1)-(4) for an abstract predicate `U` of usable ascents. -/
inductive Sel (U : ℕ → Prop) (j k : ℕ) : Prop
  | adj (d : ℕ) : U d → Meets d j k → Sel U j k
  | left (d : ℕ) : U d → ¬ Meets d j k → d + 2 ≤ j →
      (∀ e, d < e → e < j → ¬ U e) → (∀ e, U e → ¬ Meets e j k) → Sel U j k
  | right (d : ℕ) : U d → ¬ Meets d j k → k < d →
      (∀ e, k < e → e < d → ¬ U e) → (∀ e, U e → ¬ Meets e j k) →
      (∀ e, U e → ¬ e < j) → Sel U j k
  | mid : (∀ e, U e → j < e ∧ e + 1 < k) → Sel U j k

theorem select (U : ℕ → Prop) (j k : ℕ) (h : ∃ d, U d) : Sel U j k := by
  classical
  by_cases h1 : ∃ d, U d ∧ Meets d j k
  · obtain ⟨d, hd, hm⟩ := h1
    exact Sel.adj d hd hm
  · have h1' : ∀ d, U d → ¬ Meets d j k := fun d hd hm => h1 ⟨d, hd, hm⟩
    by_cases h2 : ∃ d, d < j ∧ U d
    · obtain ⟨e0, he0, hU0⟩ := h2
      have hd : U (Nat.findGreatest U (j - 1)) :=
        Nat.findGreatest_spec (P := U) (m := e0) (by omega) hU0
      have hle : Nat.findGreatest U (j - 1) ≤ j - 1 := Nat.findGreatest_le _
      have hnm := h1' _ hd
      have hj : Nat.findGreatest U (j - 1) + 1 ≠ j := by
        intro hh; exact hnm (Or.inr (Or.inr (Or.inl hh)))
      refine Sel.left _ hd hnm (by omega) ?_ h1'
      intro e he1 he2 hUe
      exact Nat.findGreatest_is_greatest he1 (by omega) hUe
    · have h2' : ∀ e, e < j → ¬ U e := fun e he hu => h2 ⟨e, he, hu⟩
      by_cases h3 : ∃ d, U d ∧ k < d
      · have hd := (Nat.find_spec h3)
        refine Sel.right (Nat.find h3) hd.1 (h1' _ hd.1) hd.2 ?_
          h1' (fun e he hl => h2' e hl he)
        intro e he1 he2 hUe
        exact Nat.find_min h3 he2 ⟨hUe, he1⟩
      · have h3' : ∀ e, U e → ¬ k < e := fun e he hl => h3 ⟨e, he, hl⟩
        refine Sel.mid ?_
        intro e he
        have hm := h1' e he
        have a1 : ¬ e < j := fun hl => h2' e hl he
        have a2 : ¬ k < e := h3' e he
        unfold Meets at hm
        omega

/-- Existence of a usable ascent feeds the selection. -/
theorem select_usable (y : Inv) (j k : ℕ) (h : ∃ d, UsableAsc y d) :
    Sel (UsableAsc y) j k := select _ j k h

/-- Reduction statement with named hypotheses: if each selection outcome
yields a good step, a good step exists. -/
theorem path_of_cases (U Good : ℕ → Prop) (j k : ℕ) (h : ∃ d, U d)
    (hAdj : ∀ d, U d → Meets d j k → Good d)
    (hL : ∀ d, U d → ¬ Meets d j k → d + 2 ≤ j →
      (∀ e, d < e → e < j → ¬ U e) → Good d)
    (hR : ∀ d, U d → ¬ Meets d j k → k < d →
      (∀ e, k < e → e < d → ¬ U e) → Good d)
    (hM : (∀ e, U e → j < e ∧ e + 1 < k) → ∃ d, U d ∧ Good d) :
    ∃ d, U d ∧ Good d := by
  rcases select U j k h with ⟨d, hd, hm⟩ | ⟨d, hd, hm, h2, h3, _⟩ |
      ⟨d, hd, hm, h2, h3, _, _⟩ | hmid
  · exact ⟨d, hd, hAdj d hd hm⟩
  · exact ⟨d, hd, hL d hd hm h2 h3⟩
  · exact ⟨d, hd, hR d hd hm h2 h3⟩
  · exact hM hmid

end IG
